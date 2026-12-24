#!/usr/bin/env python3
"""Disk admission for optional mirror imports; failure always leaves the normal Git path available."""
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys


def setting(name, default):
    value = os.environ.get(name, str(default))
    assert re.fullmatch(r'[0-9]{1,15}', value), 'invalid disk setting: ' + name
    return int(value)


def used(path):
    # Allocated bytes, including loose objects and previously retained/abandoned packs.
    return int(subprocess.check_output(['du', '-sk', str(path)], text=True).split()[0]) * 1024


def reserve():
    return setting('SITE_MIRROR_RESERVE_BYTES', 8 * 1024**3)


def pack_limit():
    size = setting('SITE_MIRROR_MAX_PACK_BYTES', 1024**3)
    assert size > 0, 'zero import limit'
    return size


def claim(objects, scratch, download, pending):
    objects, scratch = Path(objects), Path(scratch)
    # Promotion must be a rename, never another full copy on a second volume.
    assert objects.stat().st_dev == scratch.stat().st_dev, 'different object/staging volumes'
    packs = sum(len(list(p.glob('pack/*.pack'))) for p in (objects, scratch / 'objects'))
    assert packs + pending <= setting('SITE_MIRROR_MAX_PACKS', 16), 'pack count budget'
    # fetch.unpackLimit=1 and pack.writeReverseIndex=false: at most a pack and its index.
    # RLIMIT_FSIZE bounds BOTH, including bases appended when fixing a thin pack. Include
    # the bundle before downloading it, and recheck immediately before each import.
    extra = download + pending * (2 * pack_limit() + 1024**2)
    assert used(objects) + used(scratch) + extra <= setting('SITE_MIRROR_DISK_BYTES', 16 * 1024**3), 'aggregate disk budget'
    assert shutil.disk_usage(scratch).free >= reserve() + extra, 'free-space reserve'


def setup(scratch, size):
    # Like main_clone.sh, admit the archive and expanded copies before downloading.
    # Seed, filtered WS and sparse bootstrap all live on this volume, as does the bundle.
    assert shutil.disk_usage(scratch).free >= reserve() + 4 * size, 'setup free-space reserve'


if __name__ == '__main__':
    mode, *args = sys.argv[1:]
    if mode == 'claim':
        claim(args[0], args[1], int(args[2]), int(args[3]))
    elif mode == 'setup':
        setup(args[0], int(args[1]))
    elif mode == 'run':
        limit = pack_limit()
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
        os.execvp(args[0], args)
    else:
        sys.exit('unknown disk operation')

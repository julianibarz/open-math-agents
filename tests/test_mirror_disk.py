#!/usr/bin/env python3
"""Deterministic disk accounting, including disk space lost between GET and import."""
import importlib.util
import os
from pathlib import Path
import tempfile
import sys
from types import SimpleNamespace
from unittest.mock import patch

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('mirror_disk', Path(__file__).resolve().parents[1] / 'tools/mirror_disk.py')
disk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(disk)


def refused(call):
    try:
        call()
    except AssertionError:
        return
    raise AssertionError('disk admission accepted an over-budget import')


with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, {
    'SITE_MIRROR_RESERVE_BYTES': '8192', 'SITE_MIRROR_MAX_PACK_BYTES': '4096',
    'SITE_MIRROR_DISK_BYTES': '2000000', 'SITE_MIRROR_MAX_PACKS': '3',
}):
    root = Path(directory)
    objects, scratch = root / 'live', root / 'scratch'
    objects.mkdir(); scratch.mkdir()
    extra = 2 * 4096 + 1024**2
    with patch.object(disk, 'used', return_value=1024), patch.object(disk.shutil, 'disk_usage') as usage:
        usage.return_value = SimpleNamespace(free=8192 + extra + 100)
        disk.claim(objects, scratch, 100, 1)
        usage.return_value = SimpleNamespace(free=8192 + extra - 1)
        refused(lambda: disk.claim(objects, scratch, 0, 1))
        usage.return_value = SimpleNamespace(free=9999999)
        with patch.dict(os.environ, SITE_MIRROR_DISK_BYTES=str(2048 + extra - 1)):
            refused(lambda: disk.claim(objects, scratch, 0, 1))
        with patch.object(disk, 'used', return_value=1000001):
            refused(lambda: disk.claim(objects, scratch, 0, 0))
        (objects / 'pack').mkdir()
        for i in range(3): (objects / 'pack' / f'{i}.pack').touch()
        refused(lambda: disk.claim(objects, scratch, 0, 1))
        disk.claim(objects, scratch, 0, 0)
        usage.return_value = SimpleNamespace(free=8192 + 4 * 100)
        disk.setup(scratch, 100)
        usage.return_value = SimpleNamespace(free=8192 + 4 * 100 - 1)
        refused(lambda: disk.setup(scratch, 100))
print('disk accounting: exact reserve, retained aggregate, pack cap, expanded setup and import recheck passed')

#!/usr/bin/env python3
"""Generate batch bootstrap; assert hand-maintained base workflow (--check-base or --check)."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]


def check_base():
    text = (root / '.github/workflows/mirror-base.yml').read_text()
    steps = {block.split('\n', 1)[0]: block for block in text.split('      - name: ')[1:]}
    build = steps['Build a base artifact without R2 credentials']
    checkpoint = steps['Save the unchecked base checkpoint']
    check = steps['Check the base artifact without R2 credentials']
    final = steps['Save the verified base and manifest']
    assert '    timeout-minutes: 355\n' in text
    assert sum(map(int, re.findall(r'^        timeout-minutes: (\d+)$', text, re.M))) <= 355
    assert 'OMA_MIRROR_BASE_PHASE: build' in build and 'OMA_MIRROR_BASE_PHASE: check' in check
    assert '-f "$OMA_MIRROR_STATE/unchecked/base.bundle"' in build
    assert '-f "$OMA_MIRROR_STATE/unchecked/unchecked.json"' in build
    assert "echo 'unchecked=true' >> \"$GITHUB_OUTPUT\"" in build
    assert "always() && steps.artifact_build.outputs.unchecked == 'true'" in checkpoint
    assert 'name: mirror-base-unchecked\n' in checkpoint and '/state/unchecked/' in checkpoint
    assert "success() && steps.artifact_check.outcome == 'success'" in final
    assert 'name: mirror-base\n' in final and '/artifact/' in final and 'unchecked/' not in final
    assert text.index(build) < text.index(checkpoint) < text.index(check) < text.index(final)
    for block in (build, check):
        assert 'OMA_MIRROR_STORE: dir' in block and 'secrets.' not in block
    for block in (checkpoint, final):
        assert 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' in block
        assert 'retention-days: 3' in block and 'compression-level: 0' in block
        assert 'if-no-files-found: error' in block
    assert 'OMA_MIRROR_BASE_PHASE' not in steps['Build and publish a new base']
    assert '24 GiB disk headroom' in text and 'mirror_artifact.py workspace' in text


check_base()
if '--check-base' in sys.argv:
    sys.exit(0)

yaml = root / '.github/workflows/batch-pr.yml'
start = '      # BEGIN mirror bootstrap (tools/mirror_workflow.py)\n'
end = '      # END mirror bootstrap\n'
block = '''      - name: Prepare mirror bootstrap
        id: mirror_boot
        if: ${{ env.OMA_MIRROR_URL != '' }}
        env:
          NOLOCAL: ${{ steps.nolocal.outputs.nolocal }}
        run: |
          if [[ $NOLOCAL == 1 ]]; then
            mkdir -p /mnt/oma
          else
            sudo mkdir -p /mnt/oma && sudo chown "$(id -u):$(id -g)" /mnt/oma
          fi
          mkdir -p "$RUNNER_TEMP/oma-bootstrap"
          echo "day=$(date -u +%Y%m%d)" >> "$GITHUB_OUTPUT"
'''
def helper(name):
    text = (root / 'tools' / name).read_text()
    if name != 'batch_lib.sh':
        return text
    # ws_cache_fetch.sh sources batch_lib.sh beside it: only the functions it uses, without their comments.
    found = [re.search(rf'^{f}\(\) \{{.*?^\}}\n', text, re.M | re.S) for f in ('_map_throttled', 'git_told', 'git_wait')]
    if not all(found):
        sys.exit('batch_lib.sh: a function of ws_cache_fetch.sh was not found')
    return re.sub(r'^ *#.*\n|(?<=\) \{)  #.*|   # \(.*', '', ''.join(m[0] for m in found), flags=re.M)


for name in ('ws_mirror_fetch.sh', 'ws_cache_fetch.sh', 'batch_lib.sh', 'mirror_manifest.py'):
    block += f'          cat > "$RUNNER_TEMP/oma-bootstrap/{name}" <<\'OMA_BOOTSTRAP_EOF\'\n'
    block += ''.join(('          ' + line if line else '') + '\n' for line in helper(name).splitlines())
    block += '          OMA_BOOTSTRAP_EOF\n'
block += '''      - name: Main from the mirror
        id: mirror
        if: ${{ env.OMA_MIRROR_URL != '' }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          OMA_MIRROR_R2_READ_KEY_ID: ${{ secrets.OMA_MIRROR_R2_READ_KEY_ID }}
          OMA_MIRROR_R2_READ_SECRET: ${{ secrets.OMA_MIRROR_R2_READ_SECRET }}
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror
      - uses: actions/cache/restore@v4
        id: mirror_cache
        if: ${{ env.OMA_MIRROR_URL != '' && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') }}
        continue-on-error: true
        timeout-minutes: 10
        with:
          path: /mnt/oma/ws/.git
          key: oma-ws-v1-${{ steps.mirror_boot.outputs.day }}
          restore-keys: oma-ws-v1-
      - name: Main from the fallback cache
        id: mirror_cache_use
        if: ${{ env.OMA_MIRROR_URL != '' && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') && steps.mirror_cache.outputs.cache-matched-key != '' }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          RESTORED: ${{ steps.mirror_cache.outputs.cache-matched-key }}
          TODAY: ${{ steps.mirror_boot.outputs.day }}
          WS_FETCH_BUDGET: "200"
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" cache
'''
text = yaml.read_text()
a, rest = text.split(start, 1)
_, b = rest.split(end, 1)
updated = a + start + block + end + b
if '--check' in sys.argv:
    if text != updated:
        sys.exit('mirror bootstrap is out of date: run python3 tools/mirror_workflow.py')
else:
    yaml.write_text(updated)

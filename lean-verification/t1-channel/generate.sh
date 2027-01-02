#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 generate_certificates.py
for m in 2 3 4 5; do python3 emit_chunks.py "$m"; done
for m in 6 7; do python3 emit_batches.py "$m"; done

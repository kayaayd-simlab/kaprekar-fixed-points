#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 generate_ten.py
python3 emit_ten_chunks.py
python3 emit_ten_witness.py

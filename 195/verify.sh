#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean -j2 Record.lean

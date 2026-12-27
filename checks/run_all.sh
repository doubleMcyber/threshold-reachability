#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh ./run_depth3.sh
sh ./fixed-depth/run_all.sh

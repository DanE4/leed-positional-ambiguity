#!/usr/bin/env bash
# Install the pinned GAP backend (independent group-theory checker) outside the repository.
# conda-forge gap-defaults lacks Cryst/CrystCat, so those are cloned at pinned commits.
# Idempotent. Target: ${LEEDAMB_GAP_HOME:-~/.local/share/leedamb-gap} (~420 MB).
set -euo pipefail
HOME_GAP="${LEEDAMB_GAP_HOME:-$HOME/.local/share/leedamb-gap}"
CRYST=72df6ca65bd3425a7185a498a126f662f6ea7f68     # gap-packages/cryst 4.1.32
CRYSTCAT=a1be671e4e5b4159782109d543578022ab5bb7be  # gap-packages/crystcat 1.1.13
[ -x "$HOME_GAP/env/bin/gap" ] || conda create -y -q -p "$HOME_GAP/env" -c conda-forge \
  --override-channels "gap-defaults=4.16.1"
mkdir -p "$HOME_GAP/pkgs/pkg"
for spec in "cryst $CRYST" "crystcat $CRYSTCAT"; do
  set -- $spec; d="$HOME_GAP/pkgs/pkg/$1"
  [ -d "$d/.git" ] || git clone -q "https://github.com/gap-packages/$1" "$d"
  git -C "$d" fetch -q --depth 1 origin "$2" 2>/dev/null || true
  git -C "$d" -c advice.detachedHead=false checkout -q "$2"
done
echo "GAP backend ready: $HOME_GAP/env/bin/gap"

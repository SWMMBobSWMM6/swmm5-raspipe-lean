#!/bin/bash
# Copies the functions under test out of raspipe.c, unchanged, by line number.
# Usage: ./extract.sh <path to swmm5-raspipe>/src/solver/raspipe.c
set -e
SRC="$1"
echo "$(sha256sum "$SRC" | cut -c1-16)  raspipe.c" > extracted.sha
{
  echo "/* Extracted verbatim from raspipe.c (SWMM5 RASPIPE 1.3, build 239a0d3a930f). */"
  echo "/* lines 109-115: TTab */";            sed -n 109,115p "$SRC"
  echo "/* lines 123-133: TCell */";           sed -n 123,133p "$SRC"
  echo "/* lines 172-174: LDU globals */";     sed -n 172,174p "$SRC"
  echo "/* lines 305-372: tabAlloc .. cellV */"; sed -n 305,372p "$SRC"
  echo "/* lines 378-596: sparse L D U */";    sed -n 378,596p "$SRC"
  echo "/* lines 2223-2230 of advanceAll, as a function */"
  echo "static double pickStep(double RasPipeCourant, double r, double rem, double dtMin,"
  echo "                       double CourantFactor, int quiet)"
  echo "{"
  echo "    const double MAXMOVINGSTEP = 15.0;"
  echo "    double dtS = rem;"
  sed -n 2223,2230p "$SRC" | sed 's/!raspipe_isQuiet()/!quiet/'
  echo "    return dtS;"
  echo "}"
} > extracted.c

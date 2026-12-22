#!/bin/bash
# How many of the card's branch registers a program uses, from the compiler's print of it (NAME.nak):
# one more than the highest named in its last listing, where registers have their final names. A
# launch has to say this number; the compiler knows it but does not print it.
#   bash branch-registers.sh NAME.nak
grep -a -E 'bssy|bsync|bclear|bmov' "$1" | grep -a -v '%b' | grep -a -o -E '\bb[0-9]+\b' | tr -d b | sort -n | tail -1 |
  awk '{ n = $1 + 1 } END { print n + 0 }'

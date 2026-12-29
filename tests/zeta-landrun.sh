#!/usr/bin/env bash
# Comparator 75c730e already emits the outer --. Zeta23's pinned wrapper
# supplies that separator itself. Pass all options and the inner arguments
# through the unmodified wrapper, including lean4export's own separator.
set -euo pipefail
options=()
while (( $# )); do
    case "$1" in
        --best-effort|-ldd|-add-exec)
            options+=("$1")
            shift
            ;;
        --env|--ro|--rox|--rw|--rwx)
            [[ $# -ge 2 && -n "$2" && "$2" != -* ]] || exit 2
            options+=("$1" "$2")
            shift 2
            ;;
        --)
            shift
            [[ $# -gt 0 && -n "$1" && "$1" != -* ]] || exit 2
            exec "${LATH_ZETA_WRAPPER:?}" "${options[@]}" "$@"
            ;;
        *)
            echo "unexpected Comparator option $1" >&2
            exit 2
            ;;
    esac
done
echo "missing Comparator command separator" >&2
exit 2

# shellcheck shell=bash
# Sourced from a project directory: sets the variables that .github/pins/<project>.env names. That file is
# read as data; an unknown key or a malformed value is an error.
pins="$(dirname "${BASH_SOURCE[0]}")/../pins/$(basename "$PWD").env"
if [ -f "$pins" ]; then
  echo "project pins: $pins"
  while IFS='=' read -r key value || [ -n "$key" ]; do
    # A Windows checkout or editor can leave a carriage return at the end.
    key=${key%$'\r'}
    value=${value%$'\r'}
    case "$key" in
      '' | '#'*) continue ;;
      COMPARATOR_COMMIT | NANODA_COMMIT | LANDRUN_COMMIT) pattern='^[0-9a-f]{40}$' ;;
      NANODA_REPO) pattern='^https://[A-Za-z0-9._/-]+$' ;;
      SPLIT_JOBS | MANUAL_ONLY) pattern='^[01]$' ;;
      *) echo "error: $pins: unknown key $key" >&2; exit 1 ;;
    esac
    [[ "$value" =~ $pattern ]] || { echo "error: $pins: malformed value of $key" >&2; exit 1; }
    printf -v "$key" %s "$value"
  done < "$pins"
fi

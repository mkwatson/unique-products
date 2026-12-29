#!/usr/bin/env bash
# Fetch and verify the SAT CNF and LRAT certificate archive required to build
# Order.Hyperbolic3.SatLift.Proved.
#
# Usage:
#   ./Order/Hyperbolic3/scripts/fetch_satlift_data.sh
#   ./Order/Hyperbolic3/scripts/fetch_satlift_data.sh --local /path/to/satlift-certs-v1.tar.xz
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
RELEASE_TAG="${SATLIFT_RELEASE_TAG:-satlift-certs-v1}"
ARCHIVE_NAME="satlift-certs-v1.tar.xz"
ARCHIVE_SHA256="9d02418c15776647e4697f9102dcdd1830207a278cdc6bfb2356de17ab94761b"
DEFAULT_URL="https://github.com/mkwatson/unique-products/releases/download/${RELEASE_TAG}/${ARCHIVE_NAME}"
ARCHIVE_URL="${SATLIFT_ARCHIVE_URL:-$DEFAULT_URL}"
SUMS_FILE="$REPO_ROOT/Order/Hyperbolic3/SatLift/SHA256SUMS"

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

sha256_check() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1"
  else
    shasum -a 256 -c "$1"
  fi
}

LOCAL_ARCHIVE=""
if [[ "${1:-}" == "--local" ]]; then
  [[ $# -eq 2 ]] || { echo "Usage: $0 [--local PATH]" >&2; exit 2; }
  LOCAL_ARCHIVE="$2"
elif [[ $# -ne 0 ]]; then
  echo "Usage: $0 [--local PATH]" >&2
  exit 2
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

if [[ -n "$LOCAL_ARCHIVE" ]]; then
  ARCHIVE_PATH="$LOCAL_ARCHIVE"
else
  ARCHIVE_PATH="$TMP_DIR/$ARCHIVE_NAME"
  echo "Downloading $ARCHIVE_URL ..."
  curl -fL --retry 3 -o "$ARCHIVE_PATH" "$ARCHIVE_URL"
fi

ACTUAL_SHA="$(sha256_file "$ARCHIVE_PATH")"
if [[ "$ACTUAL_SHA" != "$ARCHIVE_SHA256" ]]; then
  echo "ERROR: SHA-256 mismatch for $ARCHIVE_NAME" >&2
  echo "  expected: $ARCHIVE_SHA256" >&2
  echo "  actual:   $ACTUAL_SHA" >&2
  exit 1
fi
echo "Verified archive SHA-256: $ACTUAL_SHA"

echo "Extracting SAT/LRAT certificates into $REPO_ROOT/data/satlift/ ..."
tar -C "$REPO_ROOT" -xJf "$ARCHIVE_PATH"

echo "Verifying all 20 extracted CNF/LRAT files ..."
(cd "$REPO_ROOT" && sha256_check "$SUMS_FILE")

echo "Done. You can now build the lifted SAT theorems with:"
echo "  lake build Order.Hyperbolic3.SatLift.Proved"

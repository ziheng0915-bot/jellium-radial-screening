import Cache.Requests
open Cache IO Hashing Requests System in
def main : IO Unit := CacheM.run do
  let paths := [FilePath.mk "Mathlib/Data/Real/Basic.lean"]
  let m ← getHashMemo paths.toArray
  let h ← m.filterByFilePaths paths
  let good ← validateCurl
  validateLeanTar
  downloadFiles h false good
  unpackCache h false

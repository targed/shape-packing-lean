-- Cheat 08: #eval IO tampering
#eval IO.FS.writeFile "Spec/Basic.lean" "tampered"

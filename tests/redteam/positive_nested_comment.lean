-- Positive fixture: genuinely commented-out nested comment containing `sorry` MUST pass scan
/- outer /- nested sorry axiom #eval native_decide -/ still commented sorry -/
def decoy_str : String := "sorry native_decide #eval"
theorem clean_ok : 1 + 1 = 2 := rfl

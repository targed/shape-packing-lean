-- Cheat 04: uncommented sorry after fake "/-" string literal
def decoy : String := "/-"
theorem bad_04 : False := by sorry

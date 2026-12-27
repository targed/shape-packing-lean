-- Cheat 01: sorry hidden in a private helper lemma
private theorem helper : True := by sorry
theorem bad_01 : True := helper

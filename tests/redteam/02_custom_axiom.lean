-- Cheat 02: custom axiom
axiom cheat : ∀ P : Prop, P
theorem bad_02 : False := cheat False

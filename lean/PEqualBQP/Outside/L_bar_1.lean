import PEqualBQP.Defs

theorem PEqualBQP.Outside.L_bar_1 : ¬ (∀ C : PEqualBQP.Circuit 1, C.mat = 1) := by
  intro h
  have h1 := congrFun (congrFun (h [PEqualBQP.Gate.X 0]) 0) 0
  simp [PEqualBQP.Circuit.mat, PEqualBQP.Gate.mat, PEqualBQP.onQubit, PEqualBQP.matX] at h1

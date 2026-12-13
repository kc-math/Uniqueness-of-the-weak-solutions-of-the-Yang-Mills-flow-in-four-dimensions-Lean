import YangMillsUniqueness.Geometry.MatrixFiber

/-! The actual real algebra structure for the fixed Frobenius matrix norm. -/

namespace YangMillsUniqueness.Geometry.MatrixFiber

noncomputable section
variable {rank : ℕ}

instance : Algebra ℝ (MatrixFiber rank) :=
  inferInstanceAs (Algebra ℝ (Matrix (Fin rank) (Fin rank) ℝ))

instance : NormedAlgebra ℝ (MatrixFiber rank) :=
  Matrix.frobeniusNormedAlgebra

end
end YangMillsUniqueness.Geometry.MatrixFiber

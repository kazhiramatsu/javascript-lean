import JPreservationSwitchInput

/-! Injectivity of clean, typed command tuples. The switch phases
    carry between two and seven operands. -/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}

theorem first_eq {t : Ty} {a b : E t} {xs ys : List T}
    (eq : a.val :: xs = b.val :: ys) : a = b ∧ xs = ys :=
  ⟨Subtype.ext (List.cons.inj eq).1,(List.cons.inj eq).2⟩

theorem fields2 {a1 a2 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2}
    (eq : [x1.val,x2.val] =
      [y1.val,y2.val]) :
    x1 = y1 ∧ x2 = y2 :=
  ⟨(first_eq eq).1,Subtype.ext (singleton (first_eq eq).2)⟩

theorem fields3 {a1 a2 a3 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2} {x3 y3 : E a3}
    (eq : [x1.val,x2.val,x3.val] =
      [y1.val,y2.val,y3.val]) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 :=
  ⟨(first_eq eq).1,fields2 (first_eq eq).2⟩

theorem fields4 {a1 a2 a3 a4 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2} {x3 y3 : E a3}
    {x4 y4 : E a4}
    (eq : [x1.val,x2.val,x3.val,x4.val] =
      [y1.val,y2.val,y3.val,y4.val]) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 :=
  ⟨(first_eq eq).1,fields3 (first_eq eq).2⟩

theorem fields5 {a1 a2 a3 a4 a5 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2} {x3 y3 : E a3}
    {x4 y4 : E a4} {x5 y5 : E a5}
    (eq : [x1.val,x2.val,x3.val,x4.val,x5.val] =
      [y1.val,y2.val,y3.val,y4.val,y5.val]) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 :=
  ⟨(first_eq eq).1,fields4 (first_eq eq).2⟩

theorem fields6 {a1 a2 a3 a4 a5 a6 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2} {x3 y3 : E a3}
    {x4 y4 : E a4} {x5 y5 : E a5} {x6 y6 : E a6}
    (eq : [x1.val,x2.val,x3.val,x4.val,x5.val,x6.val] =
      [y1.val,y2.val,y3.val,y4.val,y5.val,y6.val]) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 :=
  ⟨(first_eq eq).1,fields5 (first_eq eq).2⟩

theorem fields7 {a1 a2 a3 a4 a5 a6 a7 : Ty}
    {x1 y1 : E a1} {x2 y2 : E a2} {x3 y3 : E a3}
    {x4 y4 : E a4} {x5 y5 : E a5} {x6 y6 : E a6} {x7 y7 : E a7}
    (eq : [x1.val,x2.val,x3.val,x4.val,x5.val,x6.val,x7.val] =
      [y1.val,y2.val,y3.val,y4.val,y5.val,y6.val,y7.val]) :
    x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 ∧ x7 = y7 :=
  ⟨(first_eq eq).1,fields6 (first_eq eq).2⟩

end JsProof.JSCert.Typed.Invariant.Switch

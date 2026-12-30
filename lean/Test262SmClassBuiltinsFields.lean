import Test262SmClassBuiltinsRealm

/-!
Evaluate this.called on the explicit super receiver only. Each default subclass inherits its own ordinary data descriptor. The final Gets begin at two distinct receivers and look up the same property key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

open SmSuperOnce (Write)

theorem flag_written (l : Layout) : Write (key "called") (flag true) (raw l) 11 (marked l) := by
  cases l <;> exact Objects.set_iff.mpr rfl

theorem left_write (l : Layout) : Write (key "prop") (str "A") (right l) 12 (wrote l) := by
  cases l <;> exact Objects.set_iff.mpr rfl

theorem right_write (l : Layout) : Write (key "prop") (str "B") (wrote l) 14 (tagged l) := by
  cases l <;> exact Objects.set_iff.mpr rfl

theorem called (l : Layout) :
    Get deny (marked l) 11 (key "called") (.object 11) 1 (.normal (flag true),marked l) :=
  get_iff.mpr rfl

theorem first_tag (l : Layout) :
    Get deny (last l) 16 (key "prop") (.object 16) 2 (.normal (str "A"),last l) :=
  get_iff.mpr rfl

theorem second_tag (l : Layout) :
    Get deny (last l) 17 (key "prop") (.object 17) 2 (.normal (str "B"),last l) :=
  get_iff.mpr rfl

theorem siblings (l : Layout) :
    Get deny (last l) 16 (key "prop") (.object 16) 2 (.normal (str "A"),last l) ∧
    Get deny (last l) 17 (key "prop") (.object 17) 2 (.normal (str "B"),last l) :=
  ⟨first_tag _,second_tag _⟩

structure Setup (j : Job) : Prop where
  sub : Derives (realm j.shape) "sub" 9 (declared j.shape)
  explicit : Made j .explicit (declared j.shape) 10 11 (raw j.shape)
  assign : Write (key "called") (flag true) (raw j.shape) 11 (marked j.shape)
  read : Get deny (marked j.shape) 11 (key "called") (.object 11) 1 (.normal (flag true),marked j.shape)
  sub1 : Derives (marked j.shape) "sub1" 12 (left j.shape)
  sub2 : Derives (left j.shape) "sub2" 14 (right j.shape)
  stamp1 : Write (key "prop") (str "A") (right j.shape) 12 (wrote j.shape)
  stamp2 : Write (key "prop") (str "B") (wrote j.shape) 14 (tagged j.shape)
  make1 : Made j .implicit (tagged j.shape) 13 16 (first j.shape)
  make2 : Made j .implicit (first j.shape) 15 17 (last j.shape)

theorem setup (j : Job) : Setup j :=
  ⟨derives _ rfl,created _,flag_written _,called _,derives _ rfl,derives _ rfl,
    left_write _,right_write _,older _,newer _⟩

end JsProof.Test262.SmClassBuiltins

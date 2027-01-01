import JOrdinary
namespace JsProof.JSCert.Finally
open Ordinary
set_option maxHeartbeats 3000000

-- A fixed-state interpretation only for the two throw paths of this test.
abbrev T := D Unit
def w : T := .heap ⟨[],()⟩
def flag (b : Bool) : T := .val (.primitive (.flag b))
def term (b : Bool) : T := .app "expr_literal" [flag b]
def statement (b : Bool) : T := .app "stat_throw" [term b]
def raised (b : Bool) : T := .app "res_throw" [flag b]
def exitAt (b : Bool) : T := .app "out_ter" [w,raised b]
def finalizer : T := .app "Some" [statement false]
def noCatch : T := .app "None" []
def program : T := .app "stat_try" [statement true,noCatch,finalizer]
def middle : T := .app "stat_try_1" [exitAt true,noCatch,finalizer]

def op (n : String) (xs : List T) : T :=
  match n,xs with
  | "convert_literal_to_prim",[x] => x
  | "res_type",[.app "res_throw" [_]] => .app "restype_throw" []
  | "out_of_ext_stat",[.app "stat_try_1" [o,_,_]] => .app "Some" [o]
  | "out_of_ext_stat",[.app "stat_try_5" [_,o]] => .app "Some" [o]
  | _,_ => .app n xs

def holdsF : T → Prop
  | .app "abort" [.app "out_ter" [_,.app "res_throw" [_]]] => True
  | .app "abort_intercepted_stat" [.app "stat_try_1"
      [.app "out_ter" [_,.app "res_throw" [_]],.app "Some" [_],_]] => True
  | _ => False

def M : Model := ⟨T,fun _ _ => True,op,holdsF⟩
abbrev v {s : String} (x : T) : B M s := ⟨x,trivial⟩
def Runs (a result : T) := Derives M (.stat w ctx a result)

theorem raiseFlag (b : Bool) : Runs (statement b) (exitAt b) := by
  let rv := v (s := "specret value") (.app "ret" [w,flag b])
  apply Derives.red_stat_throw (v w) (v ctx) (v (term b)) (v (exitAt b)) rv
  · apply Derives.red_spec_expr_get_value (v w) (v ctx) (v (term b))
      (v (.app "out_ter" [w,flag b])) rv
    · exact Derives.red_expr_literal (v w) (v ctx) (v (flag b)) (v (flag b)) rfl
    · apply Derives.red_spec_expr_get_value_1 (v w) (v w) (v ctx) (v (flag b)) rv
      exact Derives.red_spec_ref_get_value_value (v w) (v ctx) (v (flag b))
  · exact Derives.red_stat_throw_1 (v w) (v w) (v ctx) (v (flag b))

theorem enter {r} (h : Runs middle r) : Runs program r :=
  Derives.red_stat_try (v w) (v ctx) (v (statement true)) (v noCatch) (v finalizer)
    (v r) (v (exitAt true)) (raiseFlag true) h

theorem bypass : Runs program (exitAt true) := by
  apply enter
  exact Derives.red_stat_abort (v w) (v ctx) (v middle) (v (exitAt true))
    rfl True.intro (fun h => h)

theorem cleanup : Runs program (exitAt false) := by
  apply enter
  apply Derives.red_stat_try_1_throw_no_catch (v w) (v w) (v ctx) (v (raised true))
    (v finalizer) (v (exitAt false)) rfl
  apply Derives.red_stat_try_4_finally (v w) (v ctx) (v (raised true)) (v (statement false))
    (v (exitAt false)) (v (exitAt false)) (raiseFlag false)
  exact Derives.red_stat_abort (v w) (v ctx)
    (v (.app "stat_try_5" [raised true,exitAt false])) (v (exitAt false))
    rfl True.intro (fun h => h)

def observe : T → Bool
  | .app _ [_,.app _ [.val (.primitive (.flag b))]] => b
  | _ => false

theorem overlap : ∃ x y, Runs program x ∧ Runs program y ∧ x ≠ y := by
  refine ⟨_,_,bypass,cleanup,?_⟩
  intro h
  have bad : true = false := congrArg observe h
  contradiction
end JsProof.JSCert.Finally

import Test262GlobalVisibilitySites
import ObjectGlobalBinding

/-!
The only calls are the fresh parameterless test function or direct eval of the text just stored in evalStr. Script var creates a non-configurable property. Sloppy direct eval creates a configurable one, and strict direct eval keeps a separate declarative environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalVisibility
open JsProof.Values JsProof.Objects
open JsProof.Objects.ForIn

open Constants (Addresses Site Identity)
open TopLevel (Goal)

inductive Frame where
  | script
  | called
  | direct (text : Text)
  deriving Lean.ToExpr

def Frame.dynamic : Frame → Bool
  | .direct _ => true
  | _ => false

structure Program where
  frame : Frame
  loop : Bool
  tests : List Text
  deriving Lean.ToExpr

def ObjectAt (o : Object) : Store := ⟨[o],none⟩
def varKey (name : String) : Key := .string (ascii name)
def Frame.enter (o : Object) (fn : ObjectId) : Frame → Object
  | .script => o
  | .called => o.put (varKey "test") (.data (.object fn) true true false)
  | .direct src => (o.put (varKey "evalStr") (TopLevel.varProperty .undef)).put (varKey "evalStr") (.data (.primitive (.text src)) true true false)

def Setup (f : Frame) (strict : Bool) (ids : Addresses) (o : Object) (fn : ObjectId) : Prop :=
  let t := ObjectAt (Frame.enter o fn f)
  (Goal.script strict).thisValue 0 = .object 0 ∧
    match f with
    | .script => t = ObjectAt o
    | .called => o.own (varKey "test") = none ∧ o.extensible = true ∧
        ∀ call, Get call t 0 (varKey "test") (.object 0) 1 (.normal (.object fn),t)
    | .direct src =>
      let declared := o.put (varKey "evalStr") (TopLevel.varProperty .undef)
      let h := ObjectAt declared
      TopLevel.Env.declare ⟨o,[]⟩ (.script strict) (varKey "evalStr") .variable =
        some ⟨declared,[]⟩ ∧ ∀ call,
        Set call h 0 (varKey "evalStr") (.primitive (.text src)) (.object 0) 1 (.normal true,t) ∧
        Get call t 0 (varKey "eval") (.object 0) 1 (.normal (.object (ids (.intrinsic "eval"))),t) ∧
        Get call t 0 (varKey "evalStr") (.object 0) 1 (.normal (.primitive (.text src)),t)

def Program.realm (p : Program) (ids : Addresses) :=
  table ids (ascii "eval" :: p.tests)

def Program.host (p : Program) (ids : Addresses) (fn : ObjectId) : Object :=
  Frame.enter (p.realm ids) fn p.frame

def Program.binding (p : Program) (strict : Bool) : Binding :=
  if p.frame.dynamic && strict then .declarative else .property (ascii "x") p.frame.dynamic

def Binding.declare (b : Binding) (o : Object) : Object :=
  match b with
  | .declarative => o
  | .property slot cfg => o.put (.string slot) (.data .undef true true cfg)

def Program.begin (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId) : Store :=
  let o := p.host ids fn
  ObjectAt (if p.loop then (p.binding strict).declare o else o)

variable {o : Object} {k : Text} {p : Program} {ids : Addresses} {fn : ObjectId}

theorem entered {s : Site} (f : Frame) (free : Free k) (item : installed ids o k s) (fn : ObjectId) :
    installed ids (Frame.enter o fn f) k s := by
  cases f with
  | script => exact item
  | called =>
    exact (Object.own_put_other _ (fun eq => free.2.1 (Key.string.inj eq)) _).trans item
  | direct src =>
    have ne : Key.string k ≠ varKey "evalStr" := fun eq => free.1 (Key.string.inj eq)
    exact (Object.own_put_other _ ne _).trans ((Object.own_put_other _ ne _).trans item)

theorem ordinary_start (p : Program) (strict : Bool) (ids : Addresses) (fn : ObjectId) :
    Setup p.frame strict ids (p.realm ids) fn := by
  let o := p.realm ids
  have open_ : o.extensible = true := (table_plain _ _).2
  have eval : o.own (varKey "eval") =
      some (.data (.object (ids (.intrinsic "eval"))) true false true) :=
    table_contains (s:=⟨.global,.reference (.intrinsic "eval"),true⟩) ids (.head _) rfl
  change Setup p.frame strict ids o fn
  unfold Setup
  cases p.frame with
  | script => exact ⟨rfl,rfl⟩
  | called =>
    have fresh : o.own (varKey "test") = none := table_fresh ids _ (fun free => free.2.1 rfl)
    let q := o.put (varKey "test") (.data (.object fn) true true false)
    exact ⟨rfl,fresh,open_,fun _ => ⟨_,.own (o:=q) rfl (Object.own_put _ _ _),.data⟩⟩
  | direct src =>
    have fresh : o.own (varKey "evalStr") = none := table_fresh ids _ (fun free => free.1 rfl)
    let key := varKey "evalStr"
    let v := Objects.Value.primitive (.text src)
    let d := o.put key (.data .undef true true false)
    let q := d.put key (.data v true true false)
    have ne : varKey "eval" ≠ varKey "evalStr" := by decide +kernel
    have temp : d.own key = some (.data .undef true true false) := Object.own_put _ _ _
    have freshEval : q.own (varKey "eval") = some (.data (.object (ids (.intrinsic "eval"))) true false true) :=
      (Object.own_put_other _ ne _).trans ((Object.own_put_other _ ne _).trans eval)
    refine ⟨rfl,?_,?_⟩
    · unfold TopLevel.Env.declare
      rw [fresh,open_]
      rfl
    · intro call
      refine ⟨?_,⟨_,.own (o:=q) rfl freshEval,.data⟩,⟨_,.own (o:=q) rfl (Object.own_put _ _ _),.data⟩⟩
      have set := @WriteData.replace (Option Text) (ObjectAt d) key v 0 d .undef true false rfl temp
      exact ⟨_,.own (o:=d) rfl temp,.data set⟩

theorem host_plain (p : Program) (ids : Addresses) (fn : ObjectId) :
    (p.host ids fn).prototype = none ∧ (p.host ids fn).extensible = true ∧
      (p.host ids fn).own (varKey "x") = none := by
  have noneX : (p.realm ids).own (varKey "x") = none :=
    table_fresh ids _ (fun free => free.2.2.2 rfl)
  have ok : (p.realm ids).prototype = none ∧ (p.realm ids).extensible = true := table_plain _ _
  unfold Program.host
  cases p.frame with
  | script => exact ⟨ok.1,ok.2,noneX⟩
  | called => exact ⟨ok.1,ok.2,(Object.own_put_other _
      (by decide +kernel : varKey "x" ≠ varKey "test") _).trans noneX⟩
  | direct _ =>
    have ne : varKey "x" ≠ varKey "evalStr" := by decide +kernel
    exact ⟨ok.1,ok.2,(Object.own_put_other _ ne _).trans ((Object.own_put_other _ ne _).trans noneX)⟩

end JsProof.Test262.GlobalVisibility

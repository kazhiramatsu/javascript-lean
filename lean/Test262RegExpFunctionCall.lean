import Test262RegExpFunctionBind

/-! Resolve the receiver, method and argument in order. At the
conversion site the inherited toString is reached after the failed
@@toPrimitive search. In test, exec is resolved after conversion.
Both branches reduce to the same compiled matcher on the source slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFunction
open Objects
open StringScripts (World)
open RegExpCursor (Context Method)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId)
open StringMatchIterator (builtinExec)
open PrimitiveHome (key)

def absent : Lookup := ⟨fn,.symbol Symbols.Constant.toPrimitive.id,.undef⟩
def inherited : Lookup := ⟨fn,Conversion.toStringKey,.object methodId⟩

def reads (p : Program) (c : Context) (m : Method) : List Lookup :=
  [⟨globalId,key p.receiver,.object c.id⟩, m.lookup c.id,⟨globalId,key p.name,.object fn⟩]

def suffix (c : Context) : Method → List Lookup
  | .test => [Method.exec.lookup c.id]
  | .exec => []

def library (p : Program) (c : Context) :=
  RegExpCore.dispatch (ops p.source) c.slots builtinExec

variable {p : Program} {c : Context} {h t : World}

def Converted (p : Program) (c : Context) (h : World) :=
  StringTrim.Dispatched (ops p.source).strings h fn methodId p.source h ∧
  StringTrim.Dispatched (library p c).strings h fn methodId p.source h

theorem converted (c : Context) (hit : Resolved h [absent,inherited])
    (valid : Strings.allowed p.source = true) : Converted p c h := by
  cases hit with
  | cons exotic tail =>
    cases tail with
    | cons method _ =>
      have miss := get_iff.mp exotic
      have hook := get_iff.mp method
      exact ⟨⟨h,h,miss,hook,rfl,rfl,Strings.allowed_iff.mp valid⟩,
        ⟨h,h,miss,hook,rfl,rfl,Strings.allowed_iff.mp valid⟩⟩

def Applied (p : Program) (c : Context) (h : World) (a : RegExpCore.AnswerId)
    (t : World) : Method → Prop
  | .exec => RegExpCore.exec (ops p.source) c.slots h (.object c.id) (.object fn) =
      some (.normal a,t)
  | .test => RegExpUnit.test (library p c) h (.object c.id) (.object fn) =
      some (.normal a.isSome,t)

theorem applied (coerce : Converted p c h) (read : Resolved h (suffix c m))
    (matchResult : RegExpCore.run (ops p.source) c.code h c.id p.source = some (.normal a,t)) :
    Applied p c h a t m := by
  cases m with
  | exec =>
    rw [Applied,RegExpCore.exec,c.branded,coerce.1.converted]
    exact matchResult
  | test =>
    cases read with
    | cons method _ =>
      have builtin : RegExpExec.Read (RegExpCore.dispatch (ops p.source) c.slots builtinExec)
          h c.id RegExpExec.execKey (.normal (.object builtinExec),h) := method
      rw [Applied,RegExpUnit.test,coerce.2.converted]
      change Outcome.after (RegExpExec.run (RegExpCore.dispatch _ _ _) h c.id p.source) _ = _
      rw [RegExpCore.dynamic builtin c.branded,matchResult]
      rfl

def call (p : Program) (c : Context) (m : Method) (h : World) :
    Option (RegExpCore.AnswerId × World) := do
  if resolve h (reads p c m) && resolve h [absent,inherited] &&
      Strings.allowed p.source && resolve h (suffix c m) then
    let (.normal a,t) ← RegExpCore.run (ops p.source) c.code h c.id p.source | none
    return (a,t)
  else none

structure Called (p : Program) (c : Context) (m : Method) (h : World) (a : RegExpCore.AnswerId)
    (t : World) : Prop where
  bound : Resolved h (reads p c m)
  text : Converted p c h
  method : Resolved h (suffix c m)
  executed : RegExpCore.Executed (ops p.source) c.code h c.id p.source (.normal a,t)
  branch : Applied p c h a t m

theorem called (ok : call p c m h = some (a,t)) : Called p c m h a t := by
  unfold call at ok
  split at ok
  next hits =>
    obtain ⟨left,method⟩ := Bool.and_eq_true_iff.mp hits
    obtain ⟨first,okText⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨refs,seen⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨⟨result,_⟩,ran,last⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal answer =>
      cases last
      have coerce := converted c (resolved seen) okText
      exact ⟨resolved refs,coerce,resolved method,RegExpCore.run_iff.mp ran,
        applied coerce (resolved method) ran⟩
    | _ => cases last
  next => cases ok

end JsProof.Test262.RegExpFunction

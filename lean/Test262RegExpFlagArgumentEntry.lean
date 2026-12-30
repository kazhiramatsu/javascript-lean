import Test262RegExpRecompile
import ObjectRegExpInstantiateDispatch

/-! Direct RegExp calls dispatch on IsRegExp, constructor identity
and the actual second value. Annex B.2.4.1 compile first checks the
receiver and treats a branded pattern and defined flags as an error. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagArgument
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpSetSite (Literal)
open RegExpInstantiate (dispatch Dispatched dispatched)

inductive Pattern where
  | text (s : Text)
  | literal (p : Literal)
  deriving Lean.ToExpr

inductive Action where
  | copy (target : Literal) (construct : Bool)
  | change (target : Literal) (pattern : Pattern)
  deriving Lean.ToExpr

def ops (m : Machine) :=
  {RegExpMatch.nativeOps {} 0 none with original := fun i => (m.slots i).map Objects.RegExpRecompile.Slots.source}

def evalPattern (m : Machine) : Pattern → Option (Objects.Value × Machine)
  | .text s => some (.primitive (.text s),m)
  | .literal p => do
    let (i,t) ← allocate m false p
    return (.object i,t)

inductive Evaluated (m : Machine) : Pattern → Objects.Value → Machine → Prop
  | text : Evaluated m (.text s) (.primitive (.text s)) m
  | literal : Allocated m false p i t → Evaluated m (.literal p) (.object i) t

theorem evaluated (ok : evalPattern m a = some (v,t)) : Evaluated m a v t := by
  cases a with
  | text => cases ok;exact .text
  | literal p =>
    obtain ⟨⟨i,u⟩,made,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .literal (allocated made)

def mode (construct : Bool) : RegExpDispatch.Mode := if construct then .construct else .call

def enter (m : Machine) (f : Datum) :
    Action → Option (Exit × Machine)
  | .copy p b => do
    if RegExpModifier.ctorName.check m.heap then
      let (i,u) ← allocate m false p
      dispatch (ops u) runtime (mode b) u i (.primitive f)
    else none
  | .change p a => do
    let (i,u) ← allocate m false p
    if (method i).check u.heap then
      let (v,t) ← evalPattern u a
      compile runtime t (.object i) v (.primitive f)
    else none

inductive Entered (m : Machine) (f : Datum) :
    Action → Exit × Machine → Prop
  | copy : RegExpModifier.ctorName.Read m.heap → Allocated m false p i u →
    Dispatched (ops u) runtime (mode b) u i (.primitive f) result → Entered m f (.copy p b) result
  | change : Allocated m false p i u → (method i).Read u.heap → Evaluated u a v t →
    Compiled runtime t (.object i) v (.primitive f) result → Entered m f (.change p a) result

theorem entered (ok : enter m f a = some result) : Entered m f a result := by
  cases a with
  | copy p b =>
    rw [enter] at ok
    split at ok
    next path =>
      obtain ⟨⟨i,u⟩,made,run⟩ := Assign.bind_some_iff.mp ok
      exact .copy (Lookup.read path) (allocated made) (dispatched run)
    next => cases ok
  | change p a =>
    obtain ⟨⟨i,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
    dsimp only at ok
    split at ok
    next path =>
      obtain ⟨⟨v,t⟩,arg,hit⟩ := Assign.bind_some_iff.mp ok
      exact .change (allocated made) (Lookup.read path) (evaluated arg) (compiled_iff.mp hit)
    next => cases ok

end JsProof.Test262.RegExpFlagArgument

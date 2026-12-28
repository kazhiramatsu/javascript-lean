import ObjectRegExpPairSearch
import Test262RegExpUnicodeExec

/-! A dynamic exec lookup on a fresh stateful literal. Both edition
policies use the same original flags and subject. Read and convert the
actual initialized lastIndex before locating the containing pair. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPairEdition
open Objects
open Values (Text Number)
open StringScripts (World)
open RegExpSteps (ops)
open RegExpUnicodeExec (primitive method)
open RegExpPair (Position Form)

structure Input where
  group : Bool
  flags : Text
  subject : Text
  first : Nat
  deriving Lean.ToExpr

def Input.form (p : Input) : Form := ⟨p.group,p.flags.contains 103,p.flags.contains 121⟩
def Input.indices (p : Input) := p.flags.contains 100
def Input.source (p : Input) : RegExpSyntax.Literal := ⟨p.form.code,p.flags⟩
def Input.context (p : Input) (i : ObjectId) : RegExpCursor.Context := ⟨i,p.form.code⟩
def Input.op (p : Input) := RegExpCursor.Setup.given (.number (.ofNat p.first))

def enter (p : Input) (i : ObjectId) (h : World) : Option (Number × World) := do
  if (method (p.context i)).check h then
    let (.normal s,w) ← Strings.toText ops.strings h (primitive p.subject) | none
    if s = p.subject ∧ RegExpUnicode.allowed p.form.code s = true then
      let (.normal v,t) ← get ops.getter w i RegExpExec.lastKey (.object i) ops.fuel | none
      let (.normal n,u) ← Strings.toNumber ops.strings t v | none
      if p.form.code.start n = p.first then some (n,u) else none
    else none
  else none

structure Entered (p : Input) (i : ObjectId) (h : World) (n : Number) (u : World) : Prop where
  resolved : (method (p.context i)).Read h
  allowed : RegExpUnicode.allowed p.form.code p.subject = true
  start : p.form.code.start n = p.first
  converted : ∃ w v t, Strings.Coerced ops.strings h (primitive p.subject) .string
      ops.strings.codec.asText (.normal p.subject,w) ∧
    Get ops.getter w i RegExpExec.lastKey (.object i) ops.fuel (.normal v,t) ∧
    Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber (.normal n,u)

theorem entered (ok : enter p i h = some (n,u)) : Entered p i h n u := by
  unfold enter at ok
  split at ok
  next lookup =>
    obtain ⟨⟨a,w⟩,subject,rest⟩ := Assign.bind_some_iff.mp ok
    cases a with
    | typeError | throwValue => cases rest
    | normal s =>
      dsimp only at rest
      split at rest
      next same =>
        obtain ⟨rfl,allowed⟩ := same
        obtain ⟨⟨b,t⟩,found,rest⟩ := Assign.bind_some_iff.mp rest
        cases b with
        | typeError | throwValue => cases rest
        | normal v =>
          obtain ⟨⟨c,z⟩,num,done⟩ := Assign.bind_some_iff.mp rest
          cases c with
          | typeError | throwValue => cases done
          | normal value =>
            dsimp only at done
            split at done
            next index =>
              cases done
              exact ⟨RegExpMatch.Lookup.read lookup,allowed,index,w,v,t,
                Strings.coerce_iff.mp subject,get_iff.mpr found,Strings.coerce_iff.mp num⟩
            next => cases done
      next => cases rest
  next => cases ok

end JsProof.Test262.RegExpPairEdition

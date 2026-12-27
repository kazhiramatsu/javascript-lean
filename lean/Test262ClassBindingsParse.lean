import Test262ClassBindingsProgram

/-!
Static checks cover the entire class, including code past a known throw.
Only one fresh harness error and one constructor may appear as observable
object identities. Duplicate method and private declarations are excluded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

def Definition.globals (d : Definition) : List String :=
  d.before.map Binding.name ++ d.form.holder ::
    d.after.filterMap (fun post => match post with | .alias x _ => some x | _ => none)

def Definition.hidden (d : Definition) : List String :=
  d.members.filterMap (fun item => match item with | .hidden x _ => some x | _ => none)

def Definition.methods (d : Definition) : List String :=
  d.members.filterMap (fun item => match item with | .method x _ => some x | _ => none)

def Expr.safe (d : Definition) : Expr → Bool
  | .hidden x k => d.form.inner == some x && Defaults.Read.present k d.hidden
  | _ => true

def Command.safe (d : Definition) : Command → Bool
  | .raise .. => true
  | .assign _ v => v.safe d

def Element.safe (d : Definition) : Element → Bool
  | .block b => b.code.all (Command.safe d)
  | .field _ _ v => v.safe d
  | _ => true

def Definition.asserted (d : Definition) : Bool :=
  d.after.any (fun step => match step with | .same .. | .throws .. => true | _ => false) ||
    match d.members with
    | [.block ⟨none,[]⟩] => d.after.isEmpty
    | _ => false

def Definition.valid (d : Definition) : Bool :=
  Defaults.Read.unique d.globals && Defaults.Read.unique d.hidden &&
  Defaults.Read.unique d.methods && d.members.all (Element.safe d) &&
  decide ((d.before.filter (fun item => match item.init with
      | .harness => true | _ => false)).length ≤ 1) && d.asserted

def Program.valid : Program → Bool
  | .early _ => true
  | .definition d => d.valid

def parse (ts : Tokens) : Option Program := do
  let p ← raw ts
  if p.valid then return p
  none

theorem parsed {ts p} (ok : parse ts = some p) :
    raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨r,seen,ok⟩ := Defaults.splitBind ok
  change (if r.valid then some r else none) = some p at ok
  split at ok
  · rename_i good
    cases ok
    exact ⟨seen,good⟩
  · cases ok

theorem layout {d : Definition} (ok : d.valid = true) :
    d.globals.Nodup ∧ d.hidden.Nodup ∧ d.methods.Nodup ∧ d.members.all (Element.safe d) = true := by
  rw [Definition.valid] at ok
  repeat rw [Bool.and_eq_true] at ok
  exact ⟨Defaults.Read.unique_iff.mp ok.1.1.1.1.1,Defaults.Read.unique_iff.mp ok.1.1.1.1.2,
    Defaults.Read.unique_iff.mp ok.1.1.1.2,ok.1.1.2⟩
end JsProof.Test262.ClassBindings

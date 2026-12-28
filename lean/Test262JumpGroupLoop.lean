import Test262JumpGroupBody

/-!
Loops consume their own continue sets. Numeric loop bounds provide a proposed upper limit on the number of steps. A result is accepted only with an actual trace. The unbounded-looking inner for loop must exit on its first transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)

inductive Form where
  | classic
  | pre
  | post
  deriving Lean.ToExpr

def Form.first : Form → Bool
  | .post => false
  | _ => true

def test (name : Name) (limit : Nat) (s : State) : Option Bool := do
  let n ← read name s
  guard (n ≤ 2^53 ∧ limit ≤ 2^53)
  pure (decide (n < limit))

def repeatWith (name : Name) (limit : Nat) (form : Form)
    (a : Act) (ls : List String) : TryLoop.Loop State Atom :=
  let body := match form with
    | .classic => a
    | .pre | .post => sequence bumpI a
  let update := match form with
    | .classic => bump name
    | .pre | .post => some
  ⟨test name limit,TryLoop.adapt ls body,update⟩

def forever (a : Act) (ls : List String) : TryLoop.Loop State Atom :=
  ⟨fun _ => some true,TryLoop.adapt ls a,some⟩

def drive (m : List String → TryLoop.Loop State Atom)
    (pre : Bool) (fuel : Nat) : Item :=
  fun labels => (m labels).run fuel pre .undef

def enters (m : List String → TryLoop.Loop State Atom)
    (pre : Bool) (fuel : Nat) (ls : List String) (s : State) (out : Out) : Prop :=
  ∃ e n, n ≤ fuel ∧ TryLoop.Trace (m ls) n pre .undef s (e,out.2) ∧ finish ls e = out.1

theorem drive_iff {m pre fuel ls s out} :
    wrap ls (drive m pre fuel) [] s = some out ↔ enters m pre fuel ls s out := by
  obtain ⟨r,t⟩ := out
  rw [wrapped_iff,List.nil_append]
  constructor
  · rintro ⟨e,hit,closed⟩
    obtain ⟨n,le,ran⟩ := TryLoop.run_iff.mp hit
    exact ⟨e,n,le,ran,closed⟩
  · rintro ⟨e,n,le,ran,closed⟩
    exact ⟨e,TryLoop.run_iff.mpr ⟨n,le,ran⟩,closed⟩

inductive Inner where
  | cross (first second quit : String)
  | pair (limit : Nat) (outside inside : String) (msg : Text)
  deriving Lean.ToExpr

def Inner.body : Inner → Act
  | .cross a b q => sequence count
      (sequence (branch .i 0 a) (sequence (branch .i 1 b) (stop q)))
  | .pair _ out localName msg => sequence count
      (sequence (branch .j 1 out) (sequence (resume localName) (poison msg)))

def Inner.model (p : Inner) :=
  match p with
  | .cross .. => forever p.body
  | .pair n .. => repeatWith .j n .classic p.body

def Inner.fuel : Inner → Nat
  | .cross .. => 1
  | .pair n .. => n+1

def Inner.init : Inner → State → State
  | .cross .. => id
  | .pair .. => write .j 0

def Inner.action (p : Inner) (labels : List String) : Act :=
  fun s => wrap labels (drive p.model true p.fuel) [] (p.init s)

theorem nested_iff {p : Inner} {labels s out} :
    p.action labels s = some out ↔ enters p.model true p.fuel labels (p.init s) out :=
  drive_iff

inductive Numeric where
  | direct (form : Form) (target : String) (msg : Text)
  | nested (labels : List String) (p : Inner)
  deriving Lean.ToExpr

def Numeric.form : Numeric → Form
  | .direct k .. => k
  | .nested .. => .classic

def Numeric.body : Numeric → Act
  | .direct _ target msg => increment target msg
  | .nested labels p => p.action labels

def Numeric.model (p : Numeric) (limit : Nat) :=
  repeatWith .i limit p.form p.body

def Numeric.fuel (p : Numeric) (limit : Nat) :=
  match p.form,limit with
  | .post,0 => 2
  | _,_ => limit+1

def Numeric.action (p : Numeric) (limit : Nat) (labels : List String) : Act :=
  fun s => wrap labels (drive (p.model limit) p.form.first (p.fuel limit)) [] (write .i 0 s)

theorem numeric_iff {p : Numeric} {limit labels s out} :
    p.action limit labels s = some out ↔
      enters (p.model limit) p.form.first (p.fuel limit) labels (write .i 0 s) out :=
  drive_iff

end JsProof.Test262.JumpGroup

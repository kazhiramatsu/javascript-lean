import Test262ForwardArgumentsSyntax

/-! CreateDynamicFunction for string fragments and an optional ordinary
object whose own toString returns a prefix followed by ++counter.
Parameter fragments are converted in order, then concatenated with
commas and parsed as one complete list. Only simple formals and a
single non-strict assignment body are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ForwardArguments
open BoundInvocation (Reader Input identifier distinct parameters)
open Values (Text)

def label (g : Generator) (n : Nat) := g.stem ++ NumberText.digits (n+1)

def convert (g : Option Generator) (n : Nat) :
    List Fragment → Option (List Text × Nat)
  | [] => some ([],n)
  | .literal s :: xs => do
    let (ys,m) ← convert g n xs
    return (s::ys,m)
  | .generated name :: xs => do
    let some p := g | none
    guard (decide (name = p.owner) && decide (n < 32))
    let (ys,m) ← convert g (n+1) xs
    return (label p n :: ys,m)

inductive Converted : Option Generator → Nat → List Fragment → List Text → Nat → Prop where
  | done : Converted g n [] [] n
  | string : Converted g n xs ys m → Converted g n (.literal s :: xs) (s::ys) m
  | object : n < 32 → Converted (some obj) (n+1) xs ys m →
      Converted (some obj) n (.generated obj.owner :: xs) (label obj n :: ys) m

theorem conversion {g n xs ys m} (ok : convert g n xs = some (ys,m)) :
    Converted g n xs ys m := by
  induction xs generalizing n ys m with
  | nil => cases ok; exact .done
  | cons x rest ih =>
    cases x with
    | literal =>
      obtain ⟨⟨us,j⟩,step,eq⟩ := Objects.Assign.bind_some_iff.mp ok
      cases eq
      exact .string (ih step)
    | generated name =>
      cases g with
      | none => cases ok
      | some p =>
        obtain ⟨good,step⟩ := DescriptorScripts.guard_then.mp ok
        obtain ⟨eq,room⟩ := Bool.and_eq_true_iff.mp good
        have equal : name = p.owner := of_decide_eq_true eq
        cases equal
        obtain ⟨⟨us,j⟩,tail,last⟩ := Objects.Assign.bind_some_iff.mp step
        cases last
        exact .object (of_decide_eq_true room) (ih tail)

def generated : List Fragment → Nat
  | [] => 0
  | .literal _ :: rest => generated rest
  | .generated _ :: rest => generated rest + 1

theorem count {g n xs ys m} (proof : Converted g n xs ys m) : m = n + generated xs := by
  induction proof with
  | done => rfl
  | string _ ih => exact ih
  | object _ _ ih => rw [ih,generated,Nat.succ_add]; rfl

def formals (ss : List Text) : Option (List String) := do
  let xs ← ForwardReceiver.inner (List.intercalate [44] ss)
  let (names,[]) ← parameters 32 (xs ++ [.rp]) | none
  guard (distinct names)
  return names

def formal : Reader Formal
  | .word x :: .dot :: .word "length" :: rest => do
    guard (identifier x)
    return (⟨x,true⟩,rest)
  | .word x :: rest => do
    guard (identifier x)
    return (⟨x,false⟩,rest)
  | _ => none

def rhs : Nat → Input → Option (List Formal)
  | 0,_ => none
  | n+1,ts => do
    let (head,after) ← formal ts
    match after with
    | [] | [.semi] => return [head]
    | .plus :: rest => return head :: (← rhs n rest)
    | _ => none

def body (params : List String) (src : Text) : Option Target := do
  let .word "this" :: ts ← ForwardReceiver.inner src | none
  let (k,.eq :: rest) ← ForwardReceiver.field ts | none
  let parts ← rhs 32 rest
  guard (parts.all (fun x => params.contains x.name))
  return ⟨params,k,parts⟩

def compile (g : Option Generator) (src : Source) : Option Target := do
  let (parts,_) ← convert g 0 src.parts
  let names ← formals parts
  body names src.body

def Created (g : Option Generator) (src : Source) (b : Target) : Prop :=
  ∃ parts names, Converted g 0 src.parts parts (generated src.parts) ∧
    formals parts = some names ∧ body names src.body = some b

theorem compiled {g src b} (ok : compile g src = some b) : Created g src b := by
  obtain ⟨⟨parts,n⟩,step,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨names,parsed,read⟩ := Objects.Assign.bind_some_iff.mp rest
  have converted := conversion step
  have eq := count converted
  rw [Nat.zero_add] at eq
  cases eq
  exact ⟨_,_,converted,parsed,read⟩

end JsProof.Test262.ForwardArguments

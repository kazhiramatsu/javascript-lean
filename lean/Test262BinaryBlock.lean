import Test262Binary

/-!
Compositional lexical and syntactic checkpoints. A prefix is verified
on its actual suffix, including lookahead and the line terminator bit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

namespace Block
open JsProof.Test262.Runtime (Input Token)

theorem bytes_append (a b : String) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append (f := fun (b : UInt8) => Char.ofNat b.toNat)
    (l₁ := a.toByteArray.data.toList) (l₂ := b.toByteArray.data.toList)

theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

def scan : Nat → Bool → Input → Option (Tokens × Bool × Input)
  | 0,line,cs => some ([],line,cs)
  | _+1,_,[] => none
  | n+1,line,c::cs => do
    let (part,more) ← Lex.read line c cs
    let (ts,out,rest) ← scan n part.after more
    return (part.emit line ts,out,rest)

theorem combine {n line cs ts out rest us}
    (front : scan n line cs = some (ts,out,rest))
    (back : Lex.Scanned out rest us) : Lex.Scanned line cs (ts ++ us) := by
  induction n generalizing line cs ts with
  | zero => cases front; exact back
  | succ n ih =>
    cases cs with
    | nil => cases front
    | cons c cs =>
      rw [scan] at front
      obtain ⟨⟨part,more⟩,read,front⟩ := bind_some front
      obtain ⟨⟨xs,_,_⟩,step,front⟩ := bind_some front
      cases front
      have tail := ih step
      cases part <;> exact .step read tail

def extract (s : Bool) : Nat → Tokens → Option (Program × Tokens)
  | 0,t => some ([],t)
  | _+1,[] => none
  | n+1,t :: ts => do
    let (first,more) ← Read.one s (t :: ts)
    let (next,rest) ← extract s n more
    return (first ++ next,rest)

theorem commands {s n ts first rest more}
    (front : extract s n ts = some (first,rest))
    (later : Parsed s rest more) : Parsed s ts (first ++ more) := by
  induction n generalizing ts first with
  | zero => cases front; exact later
  | succ n ih =>
    cases ts with
    | nil => cases front
    | cons t ts =>
      rw [extract] at front
      obtain ⟨⟨p,tail⟩,head,front⟩ := bind_some front
      obtain ⟨⟨q,_⟩,next,front⟩ := bind_some front
      cases front
      rw [List.append_assoc]
      exact .step head (ih next)

theorem declare_append (p q : Program) (h : World) :
    declareAll (p ++ q) h = declareAll q (declareAll p h) := by
  induction p generalizing h with
  | nil => rfl
  | cons a p ih =>
    cases a <;> exact ih _

theorem append (front : Runs s p h u) (back : Runs s q u t) :
    Runs s (p ++ q) h t := by
  induction front with
  | done => exact back
  | next step _ ih => exact .next step (ih back)

theorem assertion (seen : p.any Statement.assertion = true) (q : Program) :
    (p ++ q).any Statement.assertion = true := by
  rw [List.any_append,seen]
  rfl

end Block

end JsProof.Test262.BinaryScript

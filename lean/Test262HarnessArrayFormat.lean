import Test262HarnessArrayCompare

/-!
The failure diagnostic applies String to each existing index and
joins the mapped entries. Here the receivers are ordinary array-like
records or literals and neither map nor String has an observable callback
effect beyond reading the data. The proof accounts for skipped indices.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev Registry := List (Option Text)

def symbolName : Option Text → Text
  | none => ascii "Symbol()"
  | some s => ascii "Symbol(" ++ s ++ [41]

def symbolAt : Registry → Nat → Option (Option Text)
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => symbolAt xs i

def stringify (registry : Registry) : V → Option Text
  | .object _ => some (ascii "[object Object]")
  | .symbol i => do return symbolName (← symbolAt registry i)
  | .primitive (.text t) => some t
  | .primitive (.number .nan) => some (ascii "NaN")
  | .primitive (.number n) =>
    if n = .negZero then some [48]
    else HarnessSelf.primitive (.number n)
  | .primitive d => HarnessSelf.primitive d

/-- Map skips absent indices. A present undefined, by contrast, is
converted to the string "undefined" before join. -/
def formatOne (names : Registry) (h : World) (a : Receiver) (i : Nat) : Option (Option Text) := do
  match ← slot h a.id (indexKey i) with
  | none => some none
  | some v => return some (← stringify names v)

def fields (names : Registry) (h : World) (a : Receiver) :
    Nat → Nat → Option (List (Option Text))
  | _,0 => some []
  | i,n+1 => do
    let hd ← formatOne names h a i
    let tail ← fields names h a (i+1) n
    return hd :: tail

inductive Mapped (names : Registry) (h : World) (a : Receiver) :
    Nat → Nat → List (Option Text) → Prop where
  | done : Mapped names h a i 0 []
  | skip : slot h a.id (indexKey i) = some none →
      Mapped names h a (i+1) n tail → Mapped names h a i (n+1) (none::tail)
  | present : slot h a.id (indexKey i) = some (some v) → stringify names v = some s →
      Mapped names h a (i+1) n tail → Mapped names h a i (n+1) (some s::tail)

theorem mapped {registry h a i n xs} (ok : fields registry h a i n = some xs) :
    Mapped registry h a i n xs := by
  induction n generalizing i xs with
  | zero => cases ok; exact .done
  | succ n ih =>
    rw [fields] at ok
    obtain ⟨v,head,rest⟩ := unpack ok
    obtain ⟨tail,ys,eq⟩ := unpack rest
    cases eq
    unfold formatOne at head
    obtain ⟨slotValue,hit,done⟩ := unpack head
    cases slotValue with
    | none => cases done; exact .skip hit (ih ys)
    | some val =>
      change (stringify registry val >>= _) = some v at done
      obtain ⟨s,made,eq⟩ := unpack done
      cases eq
      exact .present hit made (ih ys)

def join : List (Option Text) → Text
  | [] => []
  | [x] => x.getD []
  | x::y::tail => x.getD [] ++ [44,32] ++ join (y::tail)

def format (names : Registry) (h : World) (r : Receiver) : Option Text := do
  sized h r
  let rows ← fields names h r 0 r.count
  return [91] ++ join rows ++ [93]

theorem formatted {names h r text} (ok : format names h r = some text) :
    Sized h r ∧ ∃ xs, Mapped names h r 0 r.count xs ∧ text = [91] ++ join xs ++ [93] := by
  unfold format at ok
  obtain ⟨_,len,rest⟩ := unpack ok
  obtain ⟨rows,observed,eq⟩ := unpack rest
  exact ⟨length_ok len,rows,mapped observed,(Option.some.inj eq).symm⟩

theorem diagnostic_hole :
    let h := HarnessSelf.initial
    let a := allocate h (Arrays.build (some 0) 1 [none]) 1
    let b := allocate a.2 (Arrays.build (some 0) 1 [some .undef]) 1
    check b.2 a.1 b.1 = some true ∧
    format [] b.2 a.1 = some (ascii "[]") ∧
    format [] b.2 b.1 = some (ascii "[undefined]") :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.HarnessArray

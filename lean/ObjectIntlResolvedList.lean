import ObjectIntlFilterInputs

/-!
A resolved locale has already passed language-tag validation. Represent
the host operation on such tags by its normalization function. There
is no assumption on its spelling, only determinism during one traversal.
A separate specialization recovers the concrete canonical tag reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResolvedRequest
open Values (Text)
open Canonical (Tags add)
open Locales (text)
open ArrayCallback.Dense (buffer data base Suffix start)
open ArraySearch (truncate toLength)

abbrev Normalize := Text → Option Text

def collect (f : Normalize) (seen : Tags) : Tags → Option Tags
  | [] => some seen
  | s::rest => do
    let name ← f s
    collect f (add seen name) rest

theorem specialize (seen xs : Tags) :
    collect Canonical.canonical seen xs = Canonical.collect seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,Canonical.collect]
    cases Canonical.canonical x with
    | none => rfl
    | some name => exact ih _

theorem duplicate (a : Text) : add [a] a = [a] := by
  have ok : Canonical.admitted a [a] = true := Canonical.admits_iff.mpr (.head _)
  rw [add,ite_eq_left ok]

theorem repeated {f : Normalize} {x a : Text} (known : f x = some a) (n : Nat) :
    collect f [] (List.replicate (n+1) x) = some [a] := by
  have step : ∀ k, collect f [a] (List.replicate k x) = some [a] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,collect,known]
      change collect f (add [a] a) _ = _
      rw [duplicate]
      exact ih
  rw [List.replicate_succ,collect,known]
  exact step n

variable {S : Type}

inductive Visited (f : Normalize) (call : Calls S) (ops : Strings.Ops S)
    (h : Heap S) (i len : Nat) : Nat → Tags → Tags → Tags → Prop where
  | done : k = len → Visited f call ops h i len k seen [] seen
  | admit : Locales.Present call h i k len (text raw) →
      Strings.Coerced ops h (text raw) .string ops.codec.asText (.normal raw,h) →
      f raw = some name →
      Visited f call ops h i len (k+1) (add seen name) rest result →
      Visited f call ops h i len k seen (raw::rest) result

structure Traversed (f : Normalize) (call : Calls S) (ops : Strings.Ops S)
    (h : Heap S) (i : ObjectId) (raw result : Tags) : Prop where
  object : ArraySearch.toObject (base call) h (.object i) = some (.normal i,h)
  length : (base call).get h i Assign.lengthKey =
    some (.normal (ArrayCallback.indexValue raw.length),h)
  number : Strings.Coerced ops h (ArrayCallback.indexValue raw.length) .number
    ops.codec.asNumber (.normal (.ofNat raw.length),h)
  captured : toLength (truncate (.ofNat raw.length)) = raw.length
  ordered : Visited f call ops h i raw.length 0 [] raw result

variable {h : Heap S} {i k : Nat} {proto : Option ObjectId} {xs : List Value}
  {f : Normalize} {seen raw result : Tags}

theorem visits (call : Calls S) (ops : Strings.Ops S)
    (node : h.node i = some (buffer proto xs)) (small : xs.length ≤ Arrays.maxLength)
    (suff : Suffix xs k (raw.map text)) (count : k + raw.length = xs.length)
    (ok : collect f seen raw = some result)
    (representable : ∀ s ∈ raw, Strings.allowed s = true) :
    Visited f call ops h i xs.length k seen raw result := by
  induction raw generalizing k seen with
  | nil => cases ok; exact .done count
  | cons x raw ih =>
    rw [collect] at ok
    cases choice : f x with
    | none => rw [choice] at ok; cases ok
    | some name =>
      rw [choice] at ok
      rw [List.map_cons] at suff
      obtain ⟨below,slot,tail⟩ := suff.next
      have string : ops.codec.asText (text x) = some (.normal x) := by
        change (if Strings.allowed x then some (Completion.normal x) else none) = _
        rw [representable x (.head _)]
        rfl
      have shift : (k+1)+raw.length = xs.length := by
        rw [Nat.add_right_comm]
        exact count
      exact .admit (Locales.present call node small below slot)
        (.value (Conversion.Exotic.run_iff.mp rfl) string) choice
        (ih tail shift ok (fun s mem => representable s (.tail _ mem)))

theorem traversed (call : Calls S) (ops : Strings.Ops S)
    (node : h.node i = some (buffer proto (raw.map text)))
    (small : raw.length ≤ Arrays.maxLength) (ok : collect f [] raw = some result)
    (representable : ∀ s ∈ raw, Strings.allowed s = true) :
    Traversed f call ops h i raw result := by
  have bound : (raw.map text).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  have read := (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue (raw.map text).length)
    (w:=true) (e:=false) (c:=false) rfl).2
  have got := visits call ops node bound (start _) (by rw [Nat.zero_add,List.length_map]) ok representable
  rw [List.length_map] at read got
  exact ⟨rfl,read,Strings.coerce_iff.mp rfl,
    ArraySearch.length_nat (Nat.le_trans small (by decide)),got⟩

end JsProof.Objects.Intl.ResolvedRequest

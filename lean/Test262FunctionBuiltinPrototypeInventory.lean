import Test262FunctionBuiltinPrototypeMath

/-! Supply concrete nonempty inventories for both editions. The
universal result also covers reorderings and omissions of optional
entries allowed by the host. The symbol is Math's @@toStringTag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

def constants : List Field := [
  .number "E" .e, .number "LN10" .ln10, .number "LN2" .ln2,
  .number "LOG10E" .log10e, .number "LOG2E" .log2e, .number "PI" .pi,
  .number "SQRT1_2" .sqrtHalf, .number "SQRT2" .sqrt2]

def sumPrecise : Method := ⟨["Math"],"sumPrecise","sumPrecise",1⟩
def inventory (later : Bool) :=
  (standard "Math").map Field.method ++ (if later then [Field.method sumPrecise] else []) ++ constants

def enumerated (xs : List Field) := xs.map (fun f => key f.label) ++ [.symbol 0]

theorem projected (xs : List Field) :
    (enumerated xs).filterMap Enumerate.onlyNames = strings xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    exact congrArg (List.cons (Enumerate.nameValue (key f.label))) ih

theorem linked (rows : Table) (known : ∀ m ∈ rows, m.owner = ["Math"] ∧ m ∈ standard "Math")
    (f : Field) (hit : f ∈ rows.map Field.method) : f.origin := by
  induction rows with
  | nil => cases hit
  | cons x xs ih =>
    cases hit with
    | head =>
      obtain ⟨ctx,base⟩ := known x (.head _)
      exact ⟨ctx,.inl base⟩
    | tail _ rest => exact ih (fun m mem => known m (.tail _ mem)) rest

theorem origins (later : Bool) (f : Field) (hit : f ∈ inventory later) : f.origin := by
  obtain terms | constant := List.mem_append.mp hit
  · obtain old | fresh := List.mem_append.mp terms
    · apply linked (standard "Math") _ f old
      intro m mem
      have owner : (standard "Math").all (fun x => decide (x.owner = ["Math"])) = true := rfl
      exact ⟨of_decide_eq_true (all_found owner _ mem),mem⟩
    · cases later
      · cases fresh
      · cases fresh with
        | head => exact ⟨rfl,.inr (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)⟩
        | tail _ none => cases none
  · unfold constants at constant
    cases constant <;> try rfl
    repeat first | rfl | (rename_i h; cases h <;> try rfl)

theorem complete (later : Bool) : Inventory (enumerated (inventory later)) (inventory later) :=
  ⟨origins later,projected _,by cases later <;> decide⟩

theorem count (later : Bool) : (inventory later).length = if later then 45 else 44 := by
  cases later <;> rfl

end JsProof.Test262.FunctionBuiltinPrototype

import JSitePlainGuard

/-!
The only external table that may introduce syntax is the optional
parser table. For an empty table no contract remains. For nonempty
tables a syntax witness suffices, regardless of the table key.

Before, After and Free are separate from Inputs and Output. In particular
a failure node contains no symbol but cannot serve as a clean operand.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def TableFree (cfg : Input) := ∀ s b p, (s,b,some p) ∈ cfg.parses → Free p
def Tables (cfg : Input) := ParserOK cfg ∧ TableFree cfg

theorem defaultTables : Tables {} := by
  refine ⟨defaultParser,?_⟩
  intro _ _ _ mem
  cases mem

theorem sourceTables {cfg : Input}
    (trees : ∀ s b p, (s,b,some p) ∈ cfg.parses → Invariant.Source .t_prog p) :
    Tables cfg := ⟨sourceParser trees, fun s b p m => source (trees s b p m)⟩

theorem entryFree {cfg : Input} {s b p : T} (valid : TableFree cfg) (ready : Free b)
    (parsed : parseEntry cfg s b = some (some p)) : Free p := by
  unfold parseEntry at parsed
  split at parsed
  · rename_i s' b' out matched
    cases parsed
    exact valid s' b' p (List.mem_of_find?_eq_some matched)
  · split at parsed
    · cases parsed
      exact node ⟨ready,trivial,trivial⟩
    · split at parsed
      · cases parsed
        exact node ⟨ready,by trivial,trivial⟩
      · split at parsed
        · cases parsed
          exact node ⟨ready,by trivial,trivial⟩
        · split at parsed
          · simp only [guard] at parsed
            split at parsed <;> simp at parsed
            subst p
            exact node ⟨ready,by trivial,trivial⟩
            cases parsed
          · contradiction

theorem parsedFree {cfg : Input} {s : E .t_string} {d b : E .t_bool}
    {c : Context} {p : Program}
    (table : TableFree cfg) (mode : Execution.validEvalFlag d c b) (parsed : parses cfg s b p) :
    Free p.val := entryFree table (bounded_bool b (evalFlagClean mode)) parsed

def Ready (j : Judgment) := Inputs j ∧ Before j
def Remainder (xs : List Judgment) := ∀ x ∈ xs, Ready x
def Prior (xs : List Judgment) := ∀ x ∈ xs, Ready x → Output x ∧ After x

def Transfer (g : Judgment) (xs : List Judgment) :=
  Inputs g → Before g → Prior xs → (Output g ∧ After g) ∧ Remainder xs

theorem ofInput {g : Judgment} (h : Invariant.InputOK g) : Ready g :=
  ⟨SiteModel.input_clean (SiteModel.input_rep h),from_input h⟩

theorem noMore : Remainder [] := by intro x mem; cases mem

theorem oneMore {a : Judgment} (h : Ready a) : Remainder [a] := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact h

theorem twoMore {a b : Judgment} (h : Ready a) (k : Ready b) : Remainder [a,b] := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact oneMore k _ tail

theorem firstChild {a : Judgment} {xs : List Judgment}
    (h : Prior (a::xs)) : Ready a → Output a ∧ After a := h _ (.head _)

theorem later {a b : Judgment} {xs : List Judgment}
    (h : Prior (a::b::xs)) : Ready b → Output b ∧ After b := h _ (.tail _ (.head _))

end JsProof.JSCert.Typed.NoSymbols

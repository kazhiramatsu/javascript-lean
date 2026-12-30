import Test262AnnexEscapeRead
import ObjectGlobalVar

/-!
A pass-through assertion is checked against an actual var binding. Equality characterizes exactly the lists in which all input units are members of the allowed set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)

theorem unchanged {s : Text} : escape s = s ↔ ∀ u ∈ s, plain u = true := by
  induction s with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons u xs ih =>
    rw [escape,emit]
    cases allowed : plain u with
    | true =>
      change u::escape xs = u::xs ↔ _
      constructor
      · intro same i hit
        cases hit with
        | head => exact allowed
        | tail _ there => exact ih.mp (List.cons.inj same).2 _ there
      · intro all
        rw [ih.mpr (fun _ here => all _ (.tail _ here))]
    | false =>
      constructor
      · intro eq
        have length := congrArg List.length eq
        have more : xs.length ≤ (escape xs).length := (encodes xs).bounded.1
        by_cases small : u < 256
        · rw [ite_eq_right (by decide),ite_eq_left small] at length
          have no : xs.length + 1 < (escape xs).length + 3 :=
            Nat.add_lt_add_of_le_of_lt more (by decide)
          exact False.elim (Nat.ne_of_gt no length)
        · rw [ite_eq_right (by decide),ite_eq_right small] at length
          have no : xs.length + 1 < (escape xs).length + 6 :=
            Nat.add_lt_add_of_le_of_lt more (by decide)
          exact False.elim (Nat.ne_of_gt no length)
      · intro all
        have yes := all _ (.head _)
        rw [allowed] at yes
        cases yes

def variableKey := key "passthrough"
def reserved := (initial .encode).heap.setNode 2
  ((global .encode).put variableKey (TopLevel.varProperty .undef))

def posted (s : Text) := reserved.setNode 2
  ((global .encode).put variableKey (TopLevel.varProperty (.primitive (.text s))))

def Fixed (strict : Bool) (s : Text) :=
  GlobalVar.Introduced 2 strict (initial .encode).heap variableKey reserved ∧
  GlobalVar.Placed 2 deny strict reserved variableKey (.primitive (.text s)) (posted s) ∧
  Get deny (posted s) 2 (key "escape") (.object 2) 1 (.normal (.object 3),posted s) ∧
  Call .encode s s ∧ ∀ u ∈ s, plain u = true

theorem fixed_iff {strict s} : check .encode s s = true ↔ Fixed strict s := by
  rw [check_iff]
  exact ⟨fun call => ⟨GlobalVar.introduced rfl _,GlobalVar.placed _ rfl _,get_iff.mpr rfl,
    call,unchanged.mp (Native.iff.mpr call.result)⟩,fun h => h.2.2.2.1⟩

def approved : Program → Bool
  | .checks k r rs => (r::rs).all (Sample.ok k)
  | .fixed s => check .encode s s

def Effects (strict : Bool) : Program → Prop
  | .checks k r rs => All k (r::rs)
  | .fixed s => Fixed strict s

theorem approved_iff {strict p} : approved p = true ↔ Effects strict p := by
  cases p
  · exact all_iff
  · exact fixed_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lex strict effective ts ∧ parse ts = some p ∧ Effects strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,scan,source,e⟩ := ok
  exact ⟨ts,p,scan,source,approved_iff.mpr e⟩

end JsProof.Test262.AnnexEscape

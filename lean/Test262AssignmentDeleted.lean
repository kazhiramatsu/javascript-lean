import Test262AssignmentDeletedDelete

/-!
The assignment's strict throw skips the arrow's second increment.
After the catch, the enclosing function performs its own increment.
Global this and its alias share the same tested receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDeleted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundEnv (increment property referenceMatch referenceError unsupported)
open CompoundAccess (require_eq)

def Program.run (p : Program) : Option World := do
  let (id,h) ← p.prepare
  let start ← increment h
  let removed ← p.erase id start
  let (error,after) := referenceError removed
  guard (referenceMatch after error)
  let done ← increment after
  guard (decide (ObjectBox.lookup done "count" = some p.expected))
  let .none ← search done id property done.nodes.length | none
  return done

def Program.check (p : Program) := p.run.isSome

def Passed (p : Program) (h : World) : Prop :=
  ∃ id before start t error u,
    p.prepare = some (id,before) ∧ increment before = some start ∧
    p.Erased id start t ∧ referenceError t = (error,u) ∧
    Objects.Assignment.Executes (p.actions id) start (.throwValue error,u) ∧
    referenceMatch u error = true ∧ increment u = some h ∧
    ObjectBox.lookup h "count" = some p.expected ∧ Search h id property h.nodes.length none

variable {p : Program} {h : World}

theorem run_iff : p.run = some h ↔ Passed p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨⟨id,before⟩,ready,next⟩ := unpack ok
    obtain ⟨start,first,next⟩ := unpack next
    obtain ⟨removed,hit,next⟩ := unpack next
    obtain ⟨_,caught,next⟩ := unpack next
    obtain ⟨_,second,next⟩ := unpack next
    obtain ⟨_,count,next⟩ := unpack next
    obtain ⟨found,search,done⟩ := unpack next
    cases found <;> cases done
    have erased := erase_iff.mp hit
    exact ⟨id,before,start,removed,_,_,ready,first,erased,rfl,erased.at_write,guarded caught,
      second,of_decide_eq_true (guarded count),search_iff.mpr search⟩
  · rintro ⟨id,before,start,t,error,u,ready,first,erased,identity,_,caught,second,count,search⟩
    refine repack ready (repack first (repack (erase_iff.mpr erased) ?_))
    rw [identity]
    refine repack (x := ()) ?_ (repack second (repack (require_eq count) (repack search.run rfl)))
    rw [caught];rfl

theorem check_iff : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed p h) (b : Passed p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) : Pass false (script false src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨rfl,ts,p,h,lexedWith lexAll bind comment lex false,read,ok⟩

theorem no_strict_script (source : String) : ¬ Pass true source := by
  intro bad
  cases bad.1
end JsProof.Test262.AssignmentDeleted

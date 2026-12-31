import Test262SmClassLabelsDelete
import Test262SmClassLabelsRead

/-!
Complete source-to-execution equivalence with distinct labels, one helper, no ignored tail statements, and a deterministic final heap. Both Script modes use the same semantics on this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def temp (s : World) : World :=
  let a := s.heap.allocate {prototype:=some 0}
  {s with heap:=a.2,tmp:=some a.1}

theorem temp_fresh (s : World) :
    let t := temp s
    t.tmp = some s.heap.nodes.length ∧ s.heap.node s.heap.nodes.length = none ∧
      t.heap.node s.heap.nodes.length = some {prototype:=some 0} :=
  ⟨rfl,s.heap.allocate_fresh {prototype:=some 0},s.heap.node_allocate _⟩

def step (s : World) : Command → Option World
  | .temp => do guard s.tmp.isNone;pure (temp s)
  | .helper => do guard (!s.helper);pure {s with helper:=true}
  | .declare d => declare s d
  | .check c => examine s c
  | .remove x => remove s x

def Step (s : World) (c : Command) (u : World) :=
  match c with
  | .temp => s.tmp.isNone = true ∧ u = temp s
  | .helper => (!s.helper) = true ∧ u = {s with helper:=true}
  | .declare d => Declared s d u
  | .check q => Examined s q u
  | .remove x => Deleted s x u

theorem step_iff {s c u} : step s c = some u ↔ Step s c u := by
  cases c with
  | temp | helper =>
    constructor
    · intro ok
      obtain ⟨_,gate,done⟩ := unpack ok
      cases done
      exact ⟨guarded gate,rfl⟩
    · rintro ⟨gate,rfl⟩;exact repack (held gate) rfl
  | declare => exact declare_iff
  | check => exact examine_iff
  | remove => exact remove_iff

def execute (s : World) : Program → Option World
  | [] => some s
  | c::cs => do execute (← step s c) cs

inductive Executed : World → Program → World → Prop
  | nil : Executed s [] s
  | next : Step s c t → Executed t cs u → Executed s (c::cs) u

theorem execute_iff {s p u} : execute s p = some u ↔ Executed s p u := by
  constructor
  · induction p generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons c cs ih =>
      intro ok
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .next (step_iff.mp one) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next run _ ih => exact repack (step_iff.mpr run) ih

theorem Executed.unique {s p t u} (a : Executed s p t) (b : Executed s p u) : t = u :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

theorem Executed.append {s a t b u} (x : Executed s a t) (y : Executed t b u) :
    Executed s (a++b) u := by
  induction x with
  | nil => exact y
  | next one _ ih => exact .next one (ih y)

def approved (p : Program) :=
  match execute initial p with
  | some s => s.helper
  | none => false

def Runs (p : Program) := ∃ s, Executed initial p s ∧ s.helper = true

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · unfold approved
    cases r : execute initial p with
    | none => intro ok;cases ok
    | some s => exact fun h => ⟨_,execute_iff.mp r,h⟩
  · rintro ⟨s,ran,ok⟩
    rw [approved,execute_iff.mpr ran]
    exact ok

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassLabels

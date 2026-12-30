import Test262SmClassInstalledRead
import Test262SmClassInstalledJoin
import Test262SmClassInstalledProbe
import Test262SmClassPrototypeLoop

/-!
Use the two separately read class bodies and the shared effectful loop. The final iterator result must be done. Neither class can replace the other, and each class repeats all checks with freshly reset slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

open SmClassPrototype (Loop loop loop_iff Visited World)

def Program.code (p : Program) (c : Nat) : Option Code :=
  if c = class1 then some p.declaration else if c = class2 then some p.expression else none

theorem sources (p : Program) :
    p.code class1 = some p.declaration ∧ p.code class2 = some p.expression := ⟨rfl,rfl⟩

def runOne (p : Program) (h : Store) (c : Nat) : Option Store := do
  let src ← p.code c
  let t ← reset h declarations
  let u ← probes src c t order
  finishGenerator src c p.expected u

def One (p : Program) (h : Store) (c : Nat) (z : Store) :=
  ∃ src t u, p.code c = some src ∧ Reset h declarations t ∧ Probes src c t order u ∧
    Generated src c p.expected u z

theorem one_iff {p h c z} : runOne p h c = some z ↔ One p h c z := by
  constructor
  · intro ok
    obtain ⟨_,chosen,ok⟩ := unpack ok
    obtain ⟨_,cleared,ok⟩ := unpack ok
    obtain ⟨_,seen,last⟩ := unpack ok
    exact ⟨_,_,_,chosen,reset_iff.mp cleared,probes_iff.mp seen,finish_iff.mp last⟩
  · rintro ⟨_,_,_,chosen,cleared,seen,last⟩
    exact repack chosen (repack (reset_iff.mpr cleared)
      (repack (probes_iff.mpr seen) (finish_iff.mpr last)))

def run (p : Program) := do loop (runOne p) (← world) classes

def Executed (p : Program) (t : World) := ∃ h, Established h ∧ Loop (One p) h classes t

theorem run_iff {p t} : run p = some t ↔ Executed p t := by
  constructor
  · intro ok
    obtain ⟨_,installed,loop⟩ := unpack ok
    exact ⟨_,world_iff.mp installed,(loop_iff one_iff).mp loop⟩
  · rintro ⟨_,installed,loop⟩
    exact repack (world_iff.mpr installed) ((loop_iff one_iff).mpr loop)

theorem Executed.in_order {p t} (ok : Executed p t) :
    ∃ a b c d, One p a class1 b ∧ One p c class2 d ∧
      ∃ j, Indexed.read t.heap j IteratorResult.doneKey = some (flag true) := by
  obtain ⟨_,_,_,_,_,_,_,visits⟩ := ok
  cases visits with
  | more _ _ _ one rest =>
    cases rest with
    | more _ _ _ two last =>
      obtain ⟨_,_,_,read⟩ := last.last
      exact ⟨_,_,_,_,one,two,_,read⟩

theorem Executed.caught {p t} (ok : Executed p t) {e} (ready : SmIntrinsicError.Ready e) :
    let t := errors e order
    Throws e order t ∧ Throws t order (errors t order) := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,left,_⟩,⟨_,_,_,_,_,right,_⟩,_⟩ := ok.in_order
  have caught := left.checked ready
  exact ⟨caught.1,(right.checked caught.2).1⟩

def approved (p : Program) := (run p).isSome
def Runs (p : Program) := ∃ t, Executed p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    cases e : run p with
    | none => rw [e] at ok;cases ok
    | some t => exact ⟨_,run_iff.mp e⟩
  · rintro ⟨_,ok⟩
    rw [approved,run_iff.mpr ok]
    rfl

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

end JsProof.Test262.SmClassInstalled

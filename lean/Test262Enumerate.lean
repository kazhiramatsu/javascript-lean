import Test262EnumerateRead
import Test262EnumerateRun

/-!
A successful Script contains at least one enumeration. Every query has
an ordered execution including the exact outcome of each property access,
and all following statements see its post-state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Step (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .request q g => Request h q g t
  | .same term a =>
    ∃ v, term.eval h = some v ∧ a.eval h = some v ∧ t = emit h (.same v v)
  | .compare x rhs =>
    ∃ left right u vs, lookup h x = some left ∧ rhs.eval h = some (right,u) ∧
      dense u right = some vs ∧ dense u left = some vs ∧ t = emit u (.compare vs vs)
  | _ => step h c = some t

theorem same_iff {h a v t} : same h v a = some t ↔
    a.eval h = some v ∧ t = emit h (.same v v) := by
  rw [same]
  constructor
  · intro yes
    obtain ⟨actual,read,yes⟩ := unpack yes
    obtain ⟨_,eq,yes⟩ := unpack yes
    have identity := (Properties.same_iff _ _).mp (guarded eq)
    subst actual
    cases yes
    exact ⟨read,rfl⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    dsimp only [Option.bind,Bind.bind]
    rw [(Properties.same_iff _ _).mpr (Eq.refl v)];rfl

theorem compare_iff {h v rhs t} : compare h v rhs = some t ↔
    ∃ right u vs, rhs.eval h = some (right,u) ∧ dense u right = some vs ∧
      dense u v = some vs ∧ t = emit u (.compare vs vs) := by
  rw [compare]
  constructor
  · intro ok
    obtain ⟨⟨right,u⟩,value,ok⟩ := unpack ok
    obtain ⟨expected,ys,ok⟩ := unpack ok
    obtain ⟨actual,xs,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    have eq : actual = expected := of_decide_eq_true (guarded same)
    subst actual
    cases ok
    exact ⟨right,u,expected,value,ys,xs,rfl⟩
  · rintro ⟨right,u,vs,value,ys,xs,rfl⟩
    rw [value]
    dsimp only [Option.bind,Bind.bind]
    rw [ys,xs]
    dsimp only [Option.bind,Bind.bind]
    rw [decide_eq_true (Eq.refl vs)];rfl

theorem step_iff {h c t} : step h c = some t ↔ Step h c t := by
  cases c with
  | request q g => exact request_iff
  | same expr a =>
    change (expr.eval h).bind (fun v => same h v a) = some t ↔ _
    rw [Assign.bind_some_iff,Step]
    exact ⟨fun ⟨v,one,two⟩ => ⟨v,one,same_iff.mp two⟩,
      fun ⟨v,one,two⟩ => ⟨v,one,same_iff.mpr two⟩⟩
  | compare x rhs =>
    change (lookup h x).bind (fun v => compare h v rhs) = some t ↔ _
    rw [Assign.bind_some_iff,Step]
    exact ⟨fun ⟨v,one,two⟩ => by
        obtain ⟨y,u,vs,parts⟩ := compare_iff.mp two
        exact ⟨v,y,u,vs,one,parts⟩,
      fun ⟨v,y,u,vs,one,parts⟩ => ⟨v,one,compare_iff.mpr ⟨y,u,vs,parts⟩⟩⟩
  | _ => exact Iff.rfl

def execute (h : World) : List Command → Option World
  | [] => some h
  | c::cs => (step h c).bind fun next => execute next cs

inductive Ran : World → List Command → World → Prop where
  | done : Ran h [] h
  | next : Step h c u → Ran u cs t → Ran h (c::cs) t

theorem execute_iff {h cs t} : execute h cs = some t ↔ Ran h cs t := by
  constructor
  · intro ok
    induction cs generalizing h with
    | nil => cases ok; exact .done
    | cons c cs ih =>
      obtain ⟨u,one,rest⟩ := unpack ok
      exact .next (step_iff.mp one) (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | next one _ ih => rw [execute,step_iff.mpr one]; exact ih

theorem Ran.unique {h cs t u} (one : Ran h cs t) (two : Ran h cs u) : t = u :=
  Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))

def Program.run (p : Program) := execute initial p.commands

def Program.check (p : Program) : Bool := p.commands.any Command.observes && p.run.isSome

def Program.Success (p : Program) : Prop :=
  p.commands.any Command.observes = true ∧ ∃ t, Ran initial p.commands t

theorem check_iff {p : Program} : p.check = true ↔ p.Success := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · intro ok
    cases run : p.run with
    | none => rw [run] at ok; cases ok.2
    | some t => exact ⟨ok.1,t,execute_iff.mp run⟩
  · rintro ⟨seen,t,h⟩
    exact ⟨seen,by rw [Program.run,execute_iff.mpr h];rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩
end JsProof.Test262.Enumerate

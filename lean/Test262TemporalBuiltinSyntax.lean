import Test262TemporalSurfaceRead
import Test262TemporalGetter
import Test262IntrinsicIntegrityRules
import ObjectTag

/-!
The constructor, an ordinary method and an instance prototype have
different [[Prototype]] and "prototype" observations. Select the entry
using only the path. The expected string and descriptor never select it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalBuiltin
open Objects
open GeneratorMeta (V str key ascii)

inductive Target where
  | now
  | ctor (owner : String)
  | method (owner : String) (proto : Bool) (name : String)
  | instanceProto (owner : String)
  deriving Lean.ToExpr

def holder (x : String) (proto : Bool) : List String :=
  if proto then ["Temporal",x,"prototype"] else ["Temporal",x]

def attached (tab : Properties.Table) (path : List String) (name : String) : Bool :=
  tab.any fun m => decide (m.owner = path) && decide (m.key = name)

theorem selected {tab path name} (ok : attached tab path name = true) :
    ∃ m, m ∈ tab ∧ m.owner = path ∧ m.key = name := by
  unfold attached at ok
  induction tab with
  | nil => cases ok
  | cons m ms ih =>
    rw [List.any_cons,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq] at ok
    rcases ok with hit | tail
    · exact ⟨m,.head _,hit⟩
    · obtain ⟨x,mem,eq⟩ := ih tail
      exact ⟨x,.tail _ mem,eq⟩

def Target.admitted : Target → Bool
  | .now => true
  | .ctor x | .instanceProto x => TemporalSurface.family x
  | .method x proto name => attached (TemporalAPI.methods x) (holder x proto) name

def Target.Listed : Target → Prop
  | .now => True
  | .ctor x | .instanceProto x => ∃ m, m ∈ TemporalAPI.constructors ∧ m.key = x
  | .method x proto name =>
    ∃ m, m ∈ TemporalAPI.methods x ∧ m.owner = holder x proto ∧ m.key = name

theorem listed {s : Target} (ok : s.admitted = true) : s.Listed := by
  cases s with
  | now => trivial
  | method _ _ _ => exact selected ok
  | _ => exact TemporalSurface.registered ok

def Target.callable : Target → Bool
  | .ctor _ | .method _ _ _ => true
  | _ => false

def Target.tag : Target → V
  | .ctor _ | .method _ _ _ => .undef
  | .now => str "Temporal.Now"
  | .instanceProto x => .primitive (.text (ascii "Temporal." ++ ascii x))

def Target.slots (s : Target) : Tagging.Slots := {callable := s.callable}

def Target.display (s : Target) : V :=
  Tagging.render (Tagging.builtin false s.slots) s.tag

inductive Query where
  | own (value : Bool)
  | typeOf (value : Values.Text)
  | read
  deriving Lean.ToExpr

structure Program where
  target : Target
  extensible : Bool
  display : Values.Text
  functionParent : Bool
  last : Query
  deriving Lean.ToExpr

def approved : Target → Query → Bool
  | .now, .read => true
  | .ctor _, .typeOf name => decide (name = ascii "object")
  | .method _ _ _, .own b | .instanceProto _, .own b => !b
  | _,_ => false

def check (p : Program) : Bool :=
  p.target.admitted && p.extensible && Properties.same p.target.display (.primitive (.text p.display)) &&
    decide (p.functionParent = p.target.callable) && approved p.target p.last

def Matches (p : Program) : Prop :=
  p.target.Listed ∧ p.extensible = true ∧ p.target.display = .primitive (.text p.display) ∧
    p.functionParent = p.target.callable ∧ approved p.target p.last = true

theorem matches_check {p : Program} (ok : check p = true) : Matches p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨listed ok.1.1.1.1,ok.1.1.1.2,(Properties.same_iff _ _).mp ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.TemporalBuiltin

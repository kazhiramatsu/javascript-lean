import Test262TemporalMonthCapStream

/-!
Materialize each array before the first read. The thirteenth
month is a freestanding sequence of calls, so no iterator and no
array are introduced for that part.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {h h' : Heap S} {vs : List Objects.Value} {v : Objects.Value} {rs : List Entry}
variable {b : Block} {bs : List Block}

inductive Extras (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period) :
    World S → List Entry → World S → Prop where
  | done {w : World S} : Extras strict r s xs w [] w
  | step {w u t : World S} {a : Entry} {rs} :
    Body strict r s xs .extra a w u → Extras strict r s xs u rs t → Extras strict r s xs w (a::rs) t

theorem extras (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (ok : rs.all (checkRow s xs .extra)) :
    ∃ t, Extras strict r s xs w rs t ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons a rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,one,e⟩ := body strict live full ok.1
    obtain ⟨t,tail,kept⟩ := ih (live.preserved e) ok.2
    exact ⟨t,.step one tail,World.append e kept⟩

def Cycle (strict : Bool) (r : Realm) (s : Civil.System) (xs : List Period)
    (b : Block) (w t : World S) :=
  b.list.isEmpty = false ∧
  if b.kind = .extra then Extras strict r s xs w b.list t
  else ∃ vs z u j, BuiltList r b.kind w b.list vs z ∧ Allocated r z vs j u ∧
    Visits strict r s xs b.kind j u 0 b.list vs t

theorem cycle (strict : Bool) (live : Live r site w) (full : Complete s xs)
    (ok : checkWith s xs b) : ∃ t, Cycle strict r s xs b w t ∧ w.extendsHeap t := by
  rw [checkWith,Bool.and_eq_true,size,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  by_cases isExtra : b.kind = .extra
  · have ready := ok.2
    rw [isExtra] at ready
    obtain ⟨t,rest,e⟩ := extras strict live full ready
    exact ⟨t,⟨ok.1.1,by rw [ite_eq_left isExtra]; exact rest⟩,e⟩
  · obtain ⟨vs,z,made,here,e⟩ := buildList r w full ok.2
    have small : vs.length ≤ Arrays.maxLength := by rw [here.length]; exact ok.1.2
    obtain ⟨u,j,table⟩ := allocate r z small
    have ex := World.append e table.kept
    have kept : Preserves z.heap u.heap := fun _ _ node => (table.kept.2 _ _ node).1
    obtain ⟨t,run,f⟩ := visit strict (live.preserved ex) full (here.keep kept) table.dense ok.2
    refine ⟨t,⟨ok.1.1,?_⟩,World.append ex f⟩
    rw [ite_eq_right isExtra]
    exact ⟨vs,z,u,j,made,table,run⟩

end JsProof.Test262.TemporalMonthCap

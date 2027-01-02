import JModelModuleGoalRead
import JModelModuleDelegatedRun

/-!
A Script containing only the declaration leaves the iterator absent
and the host state unchanged for every loader. Invocation and pulls
are a separate extension of that Script. Prove the dispatch boundary
for the full extension, including the case of an unavailable host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DelegatedFile
open Test262 Test262.DynamicYieldStar
open DelegatedRun (Walk walk_iff atCursor)
open Flow (System Runs)
variable {W Q R α : Type} {sys : System W Q R} {s : W}
  {strict : Bool} {src : String} {d : Declaration} {host : Host α} {x y : α}

def Reader (sys : System W Q R) (s : W) (strict : Bool) (src : String) (d : Declaration) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicYieldStar.parse src) s d s

theorem reader_iff : Reader sys s strict src d ↔ Parsed strict src d := by
  rw [Reader,GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply parsed _ strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.result

def Dormant (strict : Bool) (d : Declaration) :=
  ∀ {α : Type} (host : Host α) (x : α),
    Walk host (code d) (initial strict) x (ready strict d) x

theorem dormant_iff : Dormant strict d ↔ Normal strict d :=
  ⟨fun h => ⟨rfl,rfl,rfl,fun host s => walk_iff.mp (h host s)⟩,
    fun h _ host s => walk_iff.mpr (h.unchanged host s)⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (src : String) : Prop :=
  ∃ d, Reader sys s strict src d ∧ Dormant strict d

theorem file (sys : System W Q R) (s : W) (strict : Bool) (src : String) :
    DynamicYieldStar.Pass strict src ↔
    Observation sys s strict src := by
  unfold Observation
  constructor
  · rintro ⟨d,r,h⟩; exact ⟨d,reader_iff.mpr r,dormant_iff.mpr h⟩
  · rintro ⟨d,r,h⟩; exact ⟨d,reader_iff.mp r,dormant_iff.mp h⟩

theorem operands (read : Reader sys s strict src d) :
    ∃ ts t u, Runtime.Lex.Scanned true true (bytes src) ts ∧
      DynamicYieldStar.head ts = some (d.binding,t) ∧ ArrayTail t d.items u ∧
      ModuleAsync.Read.take [.rp,.semi,.rc] u = some [] := (reader_iff.mp read).body

def resumed (d : Declaration) : List Instruction :=
  (code d ++ [.invoke d.binding]) ++ List.replicate d.items.length .next

theorem all_yielded (read : Reader sys s strict src d) (host : Host α) (x : α) :
    Walk host (resumed d) (initial strict) x
      (atCursor (ready strict d) (.active false [])) x ∧
    yields host d.items.length (.active true d.items) x =
      some (d.items,.active false [],x) := by
  obtain ⟨start,last,out,_⟩ := (reader_iff.mp read).counterfactual host x
  exact ⟨DelegatedRun.append.mpr ⟨_,_,walk_iff.mpr start,walk_iff.mpr last⟩,out⟩

theorem next_iff (read : Reader sys s strict src d) :
    Walk host (resumed d ++ [.next]) (initial strict) x
      (atCursor (ready strict d) .completed) y ↔ host missing x = some y := by
  have start := (all_yielded read host x).1
  rw [DelegatedRun.append]
  constructor
  · rintro ⟨g,v,first,last⟩
    have shared := Option.some.inj ((walk_iff.mp first).symm.trans (walk_iff.mp start))
    cases shared
    exact (DelegatedRun.dispatch _).mp last
  · intro sent
    exact ⟨_,_,start,(DelegatedRun.dispatch false).mpr sent⟩

end JsProof.JSCert.Registered.DelegatedFile

import Test262TemporalValueOfRealm

/-!
An environment maps names to object references. Allocation preserves all
earlier internal slots and maps a new name to an identity outside the
old image. Payloads need no equality relation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

variable {S : Type} {r : Realm} {e : Extra} {f : Family} {w t u : World S}
  {ns ks : Names} {env env' : Env} {i : ObjectId} {p : Program} {strict : Bool}

structure Frame (r : Realm) (f : Family) (ns : Names) (env : Env) (w : World S) : Prop where
  ready : ∀ n ∈ ns, Ready r w f (env n)
  unique : ∀ x ∈ ns, ∀ y ∈ ns, env x = env y → x = y

theorem Frame.keep (locals : Frame r f ns env w) (ext : w.extendsHeap t) :
    Frame r f ns env t :=
  ⟨fun n mem => (locals.ready n mem).preserved ext,locals.unique⟩

def bind (env : Env) (n : String) (i : ObjectId) : Env := fun k => if k = n then i else env k

theorem Frame.fresh (locals : Frame r f ns env w) (none : w.heap.node i = Option.none)
    {n} (mem : n ∈ ns) : env n ≠ i := by
  intro eq
  obtain ⟨_,_,_,_,node⟩ := locals.ready n mem
  rw [eq,none] at node
  cases node

theorem Frame.append (locals : Frame r f ns env w) {n : String} (free : n ∉ ns)
    {v : Payload} (family : v.family = f) (made : w.Created r.prototype v i t) :
    Frame r f (n::ns) (bind env n i) t := by
  have old := locals.keep made.2.2.2.2.2.2
  have lookup : ∀ x ∈ ns, bind env n i x = env x :=
    fun x mem => by simp only [bind,ite_eq_right (show x ≠ n from fun eq => free (eq ▸ mem))]
  have head : bind env n i n = i := by simp [bind]
  constructor
  · intro x mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rw [head,← family]
      exact ⟨v,made.2.2.2.1,rfl,made.1,made.2.2.1⟩
    · rw [lookup x tail]
      exact old.ready x tail
  · intro x mx y my same
    rcases List.mem_cons.mp mx with rfl|xmem
    · rw [head] at same
      rcases List.mem_cons.mp my with rfl|ymem
      · rfl
      · rw [lookup _ ymem] at same
        exact False.elim (locals.fresh made.2.1 ymem same.symm)
    · rw [lookup _ xmem] at same
      rcases List.mem_cons.mp my with rfl|ymem
      · rw [head] at same
        exact False.elim (locals.fresh made.2.1 xmem same)
      · rw [lookup _ ymem] at same
        exact locals.unique _ xmem _ ymem same

theorem Frame.compare (locals : Frame r f ns env w) {x y} (a : x ∈ ns) (b : y ∈ ns) :
    decide (env x = env y) = decide (x = y) := by
  have iff : env x = env y ↔ x = y := ⟨locals.unique _ a _ b,congrArg env⟩
  exact decide_eq_decide.mpr iff

end JsProof.Test262.TemporalValueOf

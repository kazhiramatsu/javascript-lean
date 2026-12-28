import Test262RegExpSweepBindings

/-! The null observation may appear before or after the counting
loop. Thread the same heap and Script bindings through the entire
program. Fresh literal identities do not collide with earlier arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSweep
open Objects
open Values (Number)
open TopLevel (Env globalWrite)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpModifier (Entered)
open RegExpContext (Invoked)
open Objects.RegExpSweep (count)

structure NoMatch (m : Key) (q : Trial) (r : Realm) (e : Env) (t : Realm) (f : Env) : Prop where
  evaluated : Input.Evaluated r.heap q.input q.input.value
  assigned : Written e m (text q.input.value) f
  read : Read f m (text q.input.value)
  assertion : ∃ i, Entered r q.source (literal q.classes false) i t ∧
    Invoked (literal q.classes false).rule i .exec (.text q.input.value) t.heap (.normal none,t.heap)

theorem noMatch {r : Realm} (known : Frame r.heap) (cell : Bound e m .undef)
    {q : Trial} (ok : q.test false = true) :
    ∃ t, NoMatch m q r e t (globalWrite e m (text q.input.value)) ∧ Frame t.heap := by
  obtain ⟨⟨construct,valid,_⟩,empty⟩ := Trial.tested ok
  obtain ⟨written,bound⟩ := cell.write (text q.input.value)
  obtain ⟨i,t,new,state⟩ := allocate known construct
  exact ⟨t,⟨Input.evaluated valid _,written,bound.read,i,new,plain_null state valid empty⟩,
    state.known⟩

structure AllMatch (x : Names) (q : Trial) (r : Realm) (e : Env) (t : Realm) (f : Env) : Prop where
  evaluated : Input.Evaluated r.heap q.input q.input.value
  loop : ∃ i u, Entered r q.source (literal q.classes true) i u ∧ u.scope = t.scope ∧
    Initialized x e q.input.value i ∧
    Counted x q.input.value i q.classes u.heap (initializeVars x e q.input.value i) t.heap f
  source : Read f x.s (text q.input.value)
  length : Length q.input.value t.heap
  counter : Read f x.k (num (count q.classes q.input.value))
  assertion : (Number.ofNat q.input.value.length).sameValue
    (.ofNat (count q.classes q.input.value)) = true
  covers : ∀ u ∈ q.input.value, q.classes.accepts false u = true

theorem allMatch {r : Realm} (known : Frame r.heap) (ready : Ready x e)
    {q : Trial} (ok : q.test true = true) :
    ∃ t f, AllMatch x q r e t f ∧ Frame t.heap := by
  obtain ⟨⟨construct,valid,size⟩,same⟩ := Trial.tested ok
  obtain ⟨i,u,new,state⟩ := allocate known construct
  have begun := ready.initializeVars q.input.value i
  obtain ⟨h,f,iterations⟩ := counted q.classes valid state begun.registers
  obtain ⟨source,last,spec⟩ := iterations.same_iff valid
  have every := (Objects.RegExpSweep.total (s := q.input.value) (c := q.classes)).mp same
  exact ⟨{u with heap := h},f,⟨Input.evaluated valid _,⟨i,u,new,rfl,begun,iterations⟩,
    source,length _ valid size h,last,spec.mpr every,every⟩,iterations.final.known⟩

theorem AllMatch.keep (ok : AllMatch x q r e t f) (other : apart m x)
    (vacant : Bound e m v) : Bound f m v := by
  obtain ⟨_,_,_,_,_,walk⟩ := ok.loop
  exact walk.calls.keep (((vacant.keep other.1 _).keep other.2.1 _).keep other.2.2 _) other.2.2

end JsProof.Test262.RegExpSweep

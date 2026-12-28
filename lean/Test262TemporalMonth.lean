import Test262TemporalMonthOuter

/-!
Complete two-row month scripts. The options literal is allocated, but
not passed to from. An inner let binding never creates a global year.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key str)
variable {p : Program}

def options (r : Realm) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "overflow") (.fresh (str "reject"))

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) (o : Object) :=
  let id := w.heap.nodes.length
  let env := reserved p o id
  let initial := w.push (options r) none
  Fixed p id env strict ∧ initial.heap.node id = some (options r) ∧
    ∃ start out t, Declarations strict p env start ∧ start.locals = env.locals ∧
      Outer strict p r start initial out t ∧ EndState strict p r start initial out t ∧
      (p.source = .computed → out.target.own year = none) ∧ w.extendsHeap t

structure Verified (strict : Bool) (p : Program) : Prop where
  listed : p.target.Listed
  getter : "daysInMonth" ∈ TemporalAPI.getters p.kind.family.name
  bounds : Bounds p
  left : All p p.a
  right : All p p.b
  execute : ∀ (S : Type) (r : Realm) (w : World S) (o : Object),
    Live r p w → New o → Executed strict p r w o

theorem verified (h : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨known,ok,left,right⟩ := all_months.mp h
  rw [Program.known,Bool.and_eq_true] at known
  refine ⟨TemporalBuiltin.listed known.1,TemporalGetter.member known.2,ok,left,right,?_⟩
  intro S r w o live fresh
  let id := w.heap.nodes.length
  obtain ⟨reads,t,_⟩ := fixed p id o strict
  obtain ⟨start,decl,vars,locals⟩ := declare p id fresh strict
  have e := w.push_preserves (options r) none
  obtain ⟨out,u,turns,state⟩ := outer strict (live.keep e) vars ok left right
  refine ⟨reads,w.heap.node_allocate _,start,out,u,decl,locals,turns,state,?_,
    World.append e state.kept⟩
  intro src
  rw [state.lexical src]
  cases decl with
  | entries a _ _ _ | simple a _ _ => rw [src] at a;contradiction
  | computed _ init =>
    have miss := (fixed p id o strict).2.2.1
    have clear : (reserved p o id).target.own month = none := by rw [t];exact fresh.2.1
    have ext : (reserved p o id).target.extensible = true := by rw [t];exact fresh.1
    rw [Declare,TopLevel.declare_script miss clear ext] at init
    cases init
    rw [TopLevel.globalWrite]
    exact (Object.own_put_other _ (by decide : year ≠ month) _).trans
      (show (reserved p o id).target.own year = none by rw [t];exact fresh.2.2.1)

theorem realized {strict : Bool} (ok : Verified strict p) :
    Executed strict p Example.realm (Example.world p) {} :=
  ok.execute Unit _ _ _ (Example.live p) ⟨rfl,rfl,rfl,rfl⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalMonth

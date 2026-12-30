import Test262TemporalZoneTypesRealm

/-!
PlainDate.toZonedDateTime first reads item.timeZone on object inputs.
The empty object and the Duration sample both inherit no such property,
so conversion falls back to the object itself.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

open TemporalCalendar (Make Evaluate Readable)
open TemporalZoneWrong (Prepared rejected)

def Origin (r : Realm) (w : World S) : V → Prop
  | .object i => w.heap.node i = some {prototype := some r.objectProto} ∨
      w.heap.node i = some {prototype := some (r.prototype .duration)}
  | _ => True

theorem origin {sample : Sample} (made : Make r w sample v t) (ext : t.extendsHeap u) :
    Origin r u v := by
  cases made with
  | scalar | symbol => trivial
  | empty =>
    obtain ⟨_,node,_,_⟩ := World.push_state w {prototype := some r.objectProto} none
    exact Or.inl (ext.2 _ _ node).1
  | duration init =>
    obtain ⟨_,_,valid,_,_,_,node,_⟩ := init
    rw [valid.2.2.1] at node
    exact Or.inr (ext.2 _ _ node).1

def Fallback (w : World S) : V → Prop
  | .object i => ∀ call, Get call w.heap i (key "timeZone") (.object i) 3
      (.normal .undef,w.heap)
  | _ => True

theorem fallback (h : Live r te fn b w) (src : Origin r w v) : Fallback w v := by
  cases v with
  | object i =>
    intro call
    obtain ⟨o,base,next,absent⟩ := h.noZone
    rcases src with empty | duration
    · exact ⟨_,Search.parent empty rfl rfl (.missing h.root rfl rfl),Objects.Read.absent⟩
    · exact ⟨_,Search.parent duration rfl rfl (.parent base absent next
        (.missing h.root rfl rfl)),Objects.Read.absent⟩
  | _ => trivial

def Empty : V → Prop
  | .primitive (.text s) => s = []
  | _ => True

theorem empty {sample : Sample} (made : Make r w sample v t) (ok : onlyEmpty sample = true) :
    Empty v := by
  cases made with
  | scalar =>
    rename_i x
    cases x with
    | text s => cases s with
      | nil => rfl
      | cons => cases ok
    | _ => trivial
  | _ => trivial

theorem evaluate {rows : List Row} (r : Realm) (w : World S) (ok : rows.all (valid d) = true) :
    ∃ xs t, Evaluate r w rows xs t ∧ xs.length = rows.length ∧ w.extendsHeap t ∧
      ∀ c, c ∈ xs → ∀ u, t.extendsHeap u → Prepared d u c ∧ Origin r u c.value ∧ Empty c.value := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ h => by cases h⟩
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true,valid,Bool.and_eq_true,TemporalZoneWrong.valid,Bool.and_eq_true] at ok
    obtain ⟨v,u,first,wu⟩ := TemporalCalendar.make r w row.sample
    obtain ⟨x,z,pair,reads,uz⟩ := TemporalCalendar.wrap r u v row.label
    obtain ⟨xs,t,rest,size,zt,good⟩ := ih z ok.2
    refine ⟨_,_,.cons first pair rest,congrArg Nat.succ size,World.append wu (World.append uz zt),?_⟩
    intro c mem y ty
    cases mem with
    | head =>
      have ext := World.append zt ty
      have uy := World.append uz ext
      exact ⟨⟨ok.1.1.1,reads _ ext,(rejected first ok.1.1.2).later uy⟩,origin first uy,empty first ok.1.2⟩
    | tail _ sub => exact good c sub y ty

end JsProof.Test262.TemporalZoneTypes

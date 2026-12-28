import Test262TemporalNowDisplay

/-!
Split the intrinsic call from observations of the returned object.
Both undefined and an absent argument select the host time zone. The
clock input is fresh for every call and need not be monotone.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

variable {S : Type} {r : Realm} {k : Now.Kind} {w t : World S}
  {x : Sample k} {i : ObjectId}

def zoneArgument (v : Option V) : Option V :=
  match v.getD .undef with
  | .primitive .undef => some Field.zone.result
  | _ => none

def invoke (w : World S) (r : Realm) (k : Now.Kind) (x : Sample k) (args : List V) :
    Option (ObjectId × World S) := do
  if k ≠ .instant then
    let zone ← zoneArgument args.head?
    guard (zone = str "UTC")
  w.create r.proto (payload k x)

structure Called (s : Bool) (r : Realm) (k : Now.Kind) (x : Sample k) (args : List V)
    (w : World S) (i : ObjectId) (t : World S) : Prop where
  registered : (path k.name).Listed
  method : Resolved s w.heap r.root r.method (path k.name)
  run : invoke w r k x args = some (i,t)
  ok : Obtained w r.proto k x i t
  after : Live r k t

theorem called (s : Bool) (live : Live r k w) (created : Obtained w r.proto k x i t)
    (args : List V) (ok : args = [] ∨ args = [.undef]) : Called s r k x args w i t := by
  refine ⟨(listed k).1,(live.read s).1,?_,created,live.preserved created.2.2.2.2.2.2.2⟩
  rcases ok with rfl | rfl <;> cases k <;> exact created.1

def Every (k : Now.Kind) (test : ∀ {S : Type}, Realm → World S → Prop) :=
  ∀ (S : Type) (r : Realm) (w : World S), Live r k w → test r w

theorem exercised {test : ∀ {S : Type}, Realm → World S → Prop} (ok : Every k test) :
    ∃ r, ∃ w : World Unit, Live r k w ∧ test r w :=
  ⟨_,_,Fixture.live k,ok _ _ _ (Fixture.live k)⟩

def Distinct (s : Bool) (r : Realm) (w : World S) :=
  ∀ a b : Sample .instant, ∃ i t j u,
    Called s r .instant a [] w i t ∧ Called s r .instant b [] t j u ∧
    Vars s i j ∧ (Objects.Value.object i ≠ Objects.Value.object j) ∧
    u.internal i = some (payload .instant a) ∧ u.internal j = some (payload .instant b)

theorem different (s : Bool) : Every .instant (Distinct s) := by
  intro S r w live a b
  obtain ⟨i,t,j,u,l,h,ne,slots⟩ := distinct w r.proto .instant a b
  have left := called s live l [] (.inl rfl)
  exact ⟨i,t,j,u,left,called s left.after h [] (.inl rfl),variables s i j,
    fun e => ne (Objects.Value.object.inj e),slots⟩

def Two (s saved : Bool) (k : Now.Kind) (l h : List Claim) (r : Realm) (w : World S) :=
  (saved = true → ZoneRead s r w) ∧
  ∀ a b : Sample k, ∃ i t j u,
    Called s r k a [.undef] w i t ∧ Observed s r k t i saved l ∧
    Called s r k b [] t j u ∧ Observed s r k u j saved h ∧
    Pair s saved i j ∧ i ≠ j ∧
    u.internal i = some (payload k a) ∧ u.internal j = some (payload k b)

theorem two (s saved : Bool) {l h : List Claim} (a : checks k saved l = true)
    (b : checks k saved h = true) : Every k (Two s saved k l h) := by
  intro S r w live
  refine ⟨fun _ => ⟨(live.read s).2.1,rfl⟩,?_⟩
  intro x y
  obtain ⟨i,t,j,u,ca,cb,ne,slots⟩ := distinct w r.proto k x y
  have left := called s live ca [.undef] (.inr rfl)
  have right := called s left.after cb [] (.inl rfl)
  exact ⟨i,t,j,u,left,observe s left.after ca a,right,observe s right.after cb b,
    pair s saved i j,ne,slots⟩


end JsProof.Test262.TemporalNow

import Test262TemporalOrdinalCall

/-!
Both bindings start in the temporal dead zone. The first rejection
must finish before the Duration constructor is resolved. The second
call reads both initialized bindings in the resulting world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TopLevel (Env)
open TemporalBuiltin (listed Target)
open TemporalMerge (put)
open TemporalDay (Declare bound)
variable {S : Type} {r : Host} {p : Program} {v : DateValue} {d : Amount}
  {w t u : World S} {i j : ObjectId} {a : Calendars} {strict : Bool}

def receiver := key "instance"
def duration := key "oneYear"

def Runs (strict : Bool) (p : Program) (r : Host) (w : World S) (a : Calendars)
    (global : Object) : Prop :=
  ∃ e f g i v d x y j z t, Declare (.script strict) ⟨global,[]⟩ [receiver,duration] e ∧
    Opened strict r p v w a i x ∧ Initialized (.script strict) e receiver (.object i) f ∧
    f.read (.script strict) receiver = some (.object i) ∧
    f.read (.script strict) duration = none ∧
    Rejected strict r p v d x (put a i p.params.system) i (.primitive (.text p.period)) y ∧
    TemporalMove.Constructed strict r p.duration y j z ∧
    Initialized (.script strict) f duration (.object j) g ∧
    g.read (.script strict) receiver = some (.object i) ∧
    g.read (.script strict) duration = some (.object j) ∧
    Rejected strict r p v p.duration z (put a i p.params.system) i (.object j) t ∧
    Holds r p v t (put a i p.params.system) i ∧ Span r p.duration t j ∧ w.extendsHeap t

theorem runs (strict : Bool) (ok : verify p) (live : Live r p.params w) (a : Calendars)
    (global : Object) : Runs strict p r w a global := by
  obtain ⟨v,d,h⟩ := facts ok
  obtain ⟨e,decl,pending,_,_⟩ := TemporalDay.declare (.script strict)
    (e := ⟨global,[]⟩) (ks := [receiver,duration]) (by decide) (fun _ _ => rfl)
  obtain ⟨i,x,first⟩ := opened strict live h a
  obtain ⟨f,init,next⟩ := pending.start (.script strict) (.object i)
  have lx := live.keep first.kept
  obtain ⟨y,iso⟩ := rejected strict lx first.stored (.iso h.parse) h.first
  have ly := lx.keep iso.kept
  obtain ⟨j,z,span⟩ := TemporalBoundary.newSpan r y h.duration
  obtain ⟨g,bind,_⟩ := next.start (.script strict) (.object j)
  have held := (first.stored.keep iso.kept).keep span.kept
  obtain ⟨t,object⟩ := rejected strict (ly.keep span.kept) held (.stored span.span) h.second
  exact ⟨e,f,g,i,v,d,x,y,j,z,t,decl,first,init,(init.now.read _).1,bind.tdz,iso,
    ⟨(ly.resolved strict p.sub).2.1,span⟩,bind,((bind.keeps init.now).read _).1,
    (bind.now.read _).1,object,held.keep object.kept,span.span.keep object.kept,
    World.append first.kept (World.append iso.kept (World.append span.kept object.kept))⟩

structure Verified (strict : Bool) (p : Program) : Prop where
  ctor : (Target.ctor "Duration").Listed
  fromDate : p.params.factory.Listed
  method : (TemporalBoundary.target p.params p.sub).Listed
  concrete : Runs strict p TemporalBoundary.Example.realm
    (TemporalBoundary.Example.world p.params) (fun _ => none) {}
  any : ∀ (S : Type) (r : Host) (w : World S) (store : Calendars) (global : Object),
    Live r p.params w → Runs strict p r w store global

theorem verified (strict : Bool) (ok : verify p) : Verified strict p :=
  ⟨listed rfl,listed (TemporalMerge.known p.params.kind).1,TemporalBoundary.method _ _,
    runs strict ok (TemporalBoundary.Example.live _) _ _,
    fun _ _ _ a global live => runs strict ok live a global⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified strict ok⟩

end JsProof.Test262.TemporalOrdinal

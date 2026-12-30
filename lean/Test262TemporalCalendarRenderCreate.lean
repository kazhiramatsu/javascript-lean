import Test262TemporalCalendarRenderSyntax

/-!
The omitted calendar defaults to ISO. A successful explicit calendar
argument must be available on this host. A receiver stores both its ISO
payload and the calendar associated with its fresh identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {h : CalendarId.Host}
  {i j fn : ObjectId} {x y : Row} {p : Program} {v : Payload} {s : Show} {q : Plan}
  {l : List Literal} {n : Name} {b : Bag} {a : ObjectId} {c : Slots}

namespace Example
open TemporalInvalid.Example (box realm)
def world (m : Method) (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},TemporalBuiltin.Example.owner 4,box m.name 5,{},box "constructor" 7,{},
      {prototype := some 1}],()⟩,fun _ => none,0⟩

theorem live (m : Method) (f : Family) : Live realm m f (world m f) :=
  ⟨⟨_,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,Object.own_put _ _ _⟩,rfl,rfl⟩

theorem clean (m : Method) (f : Family) : Pristine realm 8 (world m f) :=
  ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩
end Example

inductive Arguments (h : CalendarId.Host) (f : Family) (l : List Literal) (v : Payload) :
    Name → List V → Prop where
  | defaultISO : calendarIndex f = some l.length → (Input.mk f l).Valid v →
      h.has Name.iso.id = true → Arguments h f l v .iso (literals l)
  | explicitGregorian : calendarIndex f = some l.length → (Input.mk f l).Valid v →
      h.has Name.gregorian.id = true →
      Arguments h f l v .gregorian (literals l ++ [text Name.gregorian.id])

structure Created (strict : Bool) (h : CalendarId.Host) (r : Realm) (p : Program)
    (v : Payload) (c : Slots) (w : World S) (n : Name) (i : ObjectId) (t : World S) : Prop where
  path : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.family.name)
  ctor : r.calls r.ctor = true
  fields : Arguments h p.family p.left v n (literals p.left ++ literals (suffix n))
  created : w.create r.prototype v = some (i,t)
  fresh : w.Created r.prototype v i t
  binding : TemporalBuiltin.Bound strict p.receiver i
  saved : Saved r t v i
  tag : attach c i n i = some n
  other : ∀ j, j ≠ i → attach c i n j = c j

theorem create (strict : Bool) (env : Intl h) (live : Live r p.plan.method p.family w)
    (ok : Checked p v s) (c : Slots) (n : Name) :
    ∃ i t, Created strict h r p v c w n i t ∧ w.extendsHeap t := by
  obtain ⟨i,t,made,fresh⟩ := World.created w r.prototype ok.source.2.2.2
  have ready : Saved r t v i :=
    ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩
  refine ⟨i,t,⟨TemporalBuiltin.resolved strict (.ctor live.first),live.constructorFn,?_,made,fresh,
    TemporalBuiltin.bound _ _ _,ready,?_,?_⟩,fresh.2.2.2.2.2.2⟩
  · cases n with
    | iso =>
      change Arguments _ _ _ _ _ (_ ++ [])
      rw [List.append_nil]
      exact .defaultISO ok.position ok.source h.mandatory
    | gregorian =>
      exact .explicitGregorian ok.position ok.source (CalendarRender.supported env _)
  · rw [attach,ite_eq_left rfl]
  · intro j ne
    rw [attach,ite_eq_right ne]

end JsProof.Test262.TemporalCalendarRender

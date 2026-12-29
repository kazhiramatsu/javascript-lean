import ObjectDateDisplay
import Test262DateJSONRealm

/-! Four distinct method identities and one shared Date prototype.
The static parse and UTC methods remain available on the constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateDisplayRealm
open Objects Objects.Dates
open Display (Style)
open GeneratorMeta (key)
open DateHintRealm (fn)
open DateJSONRealm (put)
open IntrinsicOwn (HasSlot)

def address : Style → ObjectId
  | .calendar => 20
  | .full => 19
  | .clock => 21
  | .universal => 22

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || (20 ≤ i && i ≤ 24)}

def proto := put (put (put DateJSONRealm.proto "toDateString" 20)
  "toTimeString" 21) "toUTCString" 22
def owner := put (put DateHintRealm.owner "parse" 23) "UTC" 24

def initial : World Unit :=
  let w := DateJSONRealm.world () [fn,fn,fn,fn,fn]
  {w with heap := (w.heap.setNode 0 owner).setNode 1 proto}

structure Ready (w : World Unit) : Prop where
  base : DateRealm.Live realm .getTime w
  own : ∀ m : Style, TemporalBuiltin.ValueSlot w.heap 1 m.method (address m)
  parse : TemporalBuiltin.ValueSlot w.heap 0 "parse" 23
  utc : TemporalBuiltin.ValueSlot w.heap 0 "UTC" 24
  value : TemporalBuiltin.ValueSlot w.heap 1 "valueOf" 18
  iso : TemporalBuiltin.ValueSlot w.heap 1 "toISOString" 17

theorem ready : Ready initial := by
  refine ⟨⟨⟨owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,?_,
    ⟨owner,rfl,rfl⟩,⟨owner,rfl,rfl⟩,⟨proto,rfl,rfl⟩,⟨proto,rfl,rfl⟩⟩
  intro m
  cases m <;> exact ⟨proto,rfl,rfl⟩

variable {w t : World Unit} {e : Epoch} {i : ObjectId}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.base.preserved ext,fun m => DateRealm.keeps ext (pre.own m),
    DateRealm.keeps ext pre.parse,DateRealm.keeps ext pre.utc,
    DateRealm.keeps ext pre.value,DateRealm.keeps ext pre.iso⟩

def Resolves (w : World Unit) (i : ObjectId) (m : Style) : Prop :=
  realm.calls (address m) = true ∧ ∀ call, Get call w.heap i (key m.method) (.object i) 2
    (.normal (.object (address m)),w.heap)

theorem Ready.resolves (pre : Ready w) (obj : DateRealm.Holds realm w i e) (m : Style) :
    Resolves w i m := by
  obtain ⟨_,node,own⟩ := pre.own m
  exact ⟨by cases m <;> rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node own),.data⟩⟩

theorem different {m n} (eq : address m = address n) : m = n := by
  cases m <;> cases n <;> first | rfl | cases eq

def style : String → Option Style
  | "toDateString" => some .calendar
  | "toString" => some .full
  | "toTimeString" => some .clock
  | "toUTCString" => some .universal
  | _ => none

end JsProof.Test262.DateDisplayRealm

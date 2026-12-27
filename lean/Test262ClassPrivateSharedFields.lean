import Test262ClassPrivateSharedRun

/-!
A field may call a later-declared private method because all private
methods are installed before the first field initializer. Both field
calls use the same closure and receiver. The public write cannot change
that closure or its private slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def invoked (site : Site) (i : ObjectId) (h : World) :=
  Classes.perform applyCode h ⟨site.owner,i,.undef⟩ (.call .self "m" (.literal .undef))

def staged (site : Site) (i : ObjectId) (h : World) :=
  Classes.putSlot h (site.addr i) (.method site.fn)

def paired (site : Site) : Classes.Layer :=
  let init := Classes.Action.call .self "m" (.literal .undef)
  ⟨site.owner,[("m",.method site.fn)],[⟨"a",false,init⟩,⟨"b",true,init⟩]⟩

variable {site : Site} {h u : World} {i : ObjectId} {d : Datum}

theorem paired_layer (s : Script) (fields : s.kind = .fields) (site : Site) :
    s.design.instanceLayer site = paired site := by
  rw [Script.design,fields];rfl

theorem installed_first (absent : Classes.findSlot h (site.addr i) = none) :
    Classes.initLayer applyCode i h (paired site) =
      Classes.initFields applyCode i site.owner (staged site i h) (paired site).fields := by
  have add : Classes.addMethods i site.owner h [("m",.method site.fn)] =
      (.normal (),staged site i h) := by
    unfold Site.addr at absent
    rw [Classes.addMethods,Classes.install,absent]
    rfl
  rw [Classes.initLayer]
  change (Classes.addMethods i site.owner h [("m",.method site.fn)]).bind _ = _
  rw [add];rfl

theorem field_call (method : Classes.findSlot h (site.addr i) = some (.method site.fn))
    (closed : Classes.lookup site.fn h.extra.functions = some ⟨site.owner,returned d⟩) :
    invoked site i h = some (.normal d,h) := by
  change Classes.privateCall applyCode h (site.addr i) .undef = _
  rw [Classes.privateCall,method]
  exact immediate closed i

theorem public_extra (added : Classes.define (staged site i h) i "a"
    (.fresh (.primitive d)) = some u) : u.extra = (staged site i h).extra := by
  obtain ⟨_,_,rest⟩ := unpack added
  obtain ⟨_,_,done⟩ := unpack rest
  cases done
  rfl

theorem initialized_pair
    (absent : Classes.findSlot h (site.addr i) = none)
    (closed : Classes.lookup site.fn h.extra.functions = some ⟨site.owner,returned d⟩)
    (added : Classes.define (staged site i h) i "a" (.fresh (.primitive d)) = some u)
    (freshB : Classes.findSlot u (site.addr i "b") = none) :
    Classes.initLayer applyCode i h (paired site) =
      some (.normal (),Classes.putSlot u (site.addr i "b") (.field d)) := by
  have placed : Classes.findSlot (staged site i h) (site.addr i) = some (.method site.fn) :=
    Classes.find_put ..
  have first := field_call placed closed
  have kept := (ClassPrivateMembers.field_preserves added (site.addr i)).trans placed
  have second := field_call kept (d := d) (by rw [public_extra added];exact closed)
  let init := Classes.Action.call .self "m" (.literal .undef)
  have publicField : Classes.defineField i site.owner ⟨"a",false,init⟩ d (staged site i h) =
      some (.normal (),u) := repack added rfl
  have hiddenField : Classes.defineField i site.owner ⟨"b",true,init⟩ d u =
      some (.normal (),Classes.putSlot u (site.addr i "b") (.field d)) := by
    change some (Classes.install u (site.addr i "b") (.field d)) = _
    rw [Classes.install,freshB]
  rw [installed_first absent]
  change Classes.initFields _ i _ _ [⟨"a",false,init⟩,⟨"b",true,init⟩] = _
  rw [Classes.initFields]
  refine repack first (repack publicField ?_)
  change Classes.initFields _ i _ _ [⟨"b",true,init⟩] = _
  rw [Classes.initFields]
  exact repack second (repack hiddenField rfl)
end JsProof.Test262.ClassPrivateShared

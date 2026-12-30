import ObjectTag

/-!
Object.prototype.toString on the Intl namespace object, an Intl prototype
or an initialized instance. None of these has a built-in tag recognized by
ECMA-262 §20.1.3.6. Their only customization is the ordinary well-known
symbol lookup. The third prototype-chain entry suffices for these receivers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Label
open Values
variable {S : Type}

def ops (r : Boxing.Realm S) (call : Calls S) : Tagging.Operations S where
  realm := r
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get call h i k v 3

variable {h : Heap S} {i p base : ObjectId} {o parent root : Object}
  {v : Value} {w e c : Bool}

theorem displayed (r : Boxing.Realm S) (call : Calls S)
    (node : h.node i = some o)
    (read : Get call h i Tagging.tagKey (.object i) 3 (.normal v,h)) :
    Tagging.run (ops r call) h (.object i) =
      some (.normal (Tagging.render (Tagging.ascii "Object") v),h) := by
  have ordered : Tagging.Ordered (ops r call) h (.object i) := by
    intro _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  exact (Tagging.run_iff ordered).mpr (.read (isArray:=false) (observed:=(.normal v,h))
    rfl (.ordinary node rfl rfl) (get_iff.mp read))

theorem inherited (r : Boxing.Realm S) (call : Calls S)
    (node : h.node i = some o) (empty : o.own Tagging.tagKey = none)
    (link : o.prototype = some p) (next : h.node p = some parent)
    (name : parent.own Tagging.tagKey = some (.data (.primitive (.text label)) w e c)) :
    Tagging.run (ops r call) h (.object i) = some (.normal (Tagging.surround label),h) :=
  displayed (v:=.primitive (.text label)) r call node
    ⟨_,.parent node empty link (.own next name),.data⟩

theorem fallback (r : Boxing.Realm S) (call : Calls S)
    (node : h.node i = some o) (empty : o.own Tagging.tagKey = none)
    (link : o.prototype = some p) (next : h.node p = some parent)
    (gone : parent.own Tagging.tagKey = none) (up : parent.prototype = some base)
    (last : h.node base = some root) (absent : root.own Tagging.tagKey = none)
    (stop : root.prototype = none) :
    Tagging.run (ops r call) h (.object i) =
      some (.normal (Tagging.surround (Tagging.ascii "Object")),h) :=
  displayed (v:=.undef) r call node
    ⟨_,.parent node empty link (.parent next gone up (.missing last absent stop)),.absent⟩

end JsProof.Objects.Intl.Label

import Test262LiteralProtoField

/-!
Assignment is the counterfactual operation in both cases. A read-only inherited property rejects assignment, while an inherited setter receives the original receiver and can throw. Neither is consulted during the corresponding literal definition. Changing the kind of a configurable property and then defining its setter retains the new getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
open Values (Text)
open Objects (Heap Object Descriptor ObjectId Key)
open GeneratorMeta (num flag key ascii fn unpack repack objectProto functionProto)
open LiteralMethod (Probe Closure Registry fresh own value retrieve)
open Objects.Properties (Fields Applied)
variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object}

theorem inherited_readonly {k base v parent old e c n}
    (node : h.node i = some o) (openObj : o.extensible = true)
    (missing : o.own (.string k) = none) (ordinary : special false k = false)
    (proto : o.prototype = some base)
    (inherited : Objects.Search h base (.string k) n (some ⟨parent,.data old false e c⟩))
    (calls : Objects.Calls S) :
    Objects.Set calls h i (.string k) v (.object i) (n+1) (.normal false,h) ∧
    ∃ t, field h i false k v = some t ∧ own t i (.string k) = some (.fresh v) ∧
      t.extra = h.extra ∧ ∀ j, j ≠ i → t.node j = h.node j :=
  ⟨⟨_,.parent node missing proto inherited,.readonly⟩,shadows node openObj missing false ordinary⟩

theorem inherited_setter {base parent get set e c n p t}
    (node : h.node i = some o) (missing : o.own magic = none)
    (proto : o.prototype = some base)
    (inherited : Objects.Search h base magic n (some ⟨parent,.accessor get (some set) e c⟩))
    (calls : Objects.Calls S) (ok : field h i false LiteralProto.proto (.object p) = some t) :
    Objects.Set calls h i magic (.object p) (.object i) (n+1)
      (Objects.Outcome.map (fun _ => true) (calls set (.object i) [.object p] h)) ∧
      t.node i = some {o with prototype := some p} ∧ t.extra = h.extra ∧
      ∀ j, j ≠ i → t.node j = h.node j :=
  ⟨⟨_,.parent node missing proto inherited,.setter⟩,special_object ok node⟩

theorem setter_preserves_getter {k g old setter after}
    (hit : o.own k = some (.accessor (some g) old true true))
    (ok : Applied o k (LiteralMethod.Kind.setter.fields setter) after) :
    after.own k = some (.accessor (some g) (some setter) true true) := by
  obtain ⟨d,⟨_,allowed⟩,result⟩ := ok.result
  rw [hit] at allowed
  obtain ⟨_,rfl⟩ := allowed
  exact result

theorem getter_replaces_data {k old g after}
    (hit : o.own k = some (.fresh old))
    (ok : Applied o k (LiteralMethod.Kind.getter.fields g) after) :
    after.own k = some (.accessor (some g) none true true) := by
  obtain ⟨d,⟨_,allowed⟩,result⟩ := ok.result
  rw [hit] at allowed
  obtain ⟨_,rfl⟩ := allowed
  exact result

end JsProof.Test262.LiteralProto

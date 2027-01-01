import JIntro

namespace JsProof.JSCert.Ordinary
open Objects
set_option maxHeartbeats 2000000
variable {S : Type}

-- A positive fragment model: unhandled operators stay symbolic.
inductive D (S : Type) where
  | heap (h : Heap S)
  | val (v : Objects.Value)
  | key (k : Key)
  | attr (a : Descriptor)
  | app (s : String) (xs : List (D S))

def location (i : ObjectId) : D S := .val (.object i)
def opt : Option Descriptor → D S
  | none => .app "None" []
  | some d => .app "Some" [.attr d]
def desc : Option Descriptor → D S
  | none => .app "full_descriptor_undef" []
  | some d => .attr d

def operation (s : String) (xs : List (D S)) : D S :=
  match s,xs with
  | "dret", _ => .app "ret" xs
  | "full_descriptor_some", [d] | "attributes_data_of", [d]
  | "attributes_accessor_of", [d] => d
  | "attributes_data_value", [.attr (.data v _ _ _)] => .val v
  | "attributes_accessor_get", [.attr (.accessor none _ _ _)] => .val .undef
  | "attributes_accessor_get", [.attr (.accessor (some i) _ _ _)] => location i
  | "undef", [] => .val .undef
  | "null", [] => .val (.primitive .null)
  | _,_ => .app s xs

def holds : D S → Prop
  | .app "object_method" [.app meth [],.heap h,.val (.object i),.app tag []] =>
    (∃ obj, h.node i = some obj) ∧
    ((meth,tag) ∈ [("object_get_","builtin_get_default"),
      ("object_get_prop_","builtin_get_prop_default"),
      ("object_get_own_prop_","builtin_get_own_prop_default")])
  | .app "object_property" [.heap h,.val (.object i),.key k,a] =>
    ∃ obj, h.node i = some obj ∧ opt (obj.own k) = a
  | .app "object_proto" [.heap h,.val (.object i),v] =>
    ∃ obj, h.node i = some obj ∧
      v = .val ((obj.prototype.map Objects.Value.object).getD (.primitive .null))
  | _ => False

-- Tags are erased in this interpretation; there is no converse soundness claim.
def model (S : Type) : Model := ⟨D S,fun _ _ => True,operation,holds⟩
abbrev box {s : String} (x : D S) : B (model S) s := ⟨x,trivial⟩
def ctx : D S := .app "context" []
def answer (h : Heap S) (d : Option Descriptor) : D S :=
  .app "ret" [.heap h,desc d]
def own (h : Heap S) (i : ObjectId) (k : Key) (d : Option Descriptor) :=
  Derives (model S) (.spec (.heap h) ctx (.app "spec_object_get_own_prop" [location i,.key k]) (answer h d))
def searchRel (h : Heap S) (i : ObjectId) (k : Key) (d : Option Descriptor) :=
  Derives (model S) (.spec (.heap h) ctx (.app "spec_object_get_prop" [location i,.key k]) (answer h d))

variable {h : Heap S} {i : ObjectId} {k : Key} {a : Object}
theorem own_of_node (live : h.node i = some a) (k : Key) : own h i k (a.own k) := by
  apply Derives.red_spec_object_get_own_prop (box (.heap h)) (box ctx)
    (box (location i)) (box (.key k)) (box (.app "builtin_get_own_prop_default" []))
    (box (answer h (a.own k)))
  · exact ⟨⟨a,live⟩,.tail _ (.tail _ (.head _))⟩
  apply Derives.red_spec_object_get_own_prop_1_default (box (.heap h)) (box ctx)
    (box (location i)) (box (.key k)) (box (opt (a.own k))) (box (answer h (a.own k)))
  · exact ⟨a,live,rfl⟩
  cases a.own k with
  | none =>
    exact Derives.red_spec_object_get_own_prop_2_none (box (.heap h)) (box ctx)
      (box (location i)) (box (.key k))
  | some d =>
    exact Derives.red_spec_object_get_own_prop_2_some_data (box (.heap h)) (box ctx)
      (box (location i)) (box (.key k)) (box (.attr d))

theorem startSearch (live : h.node i = some a) (d : Option Descriptor)
    (rest : Derives (model S) (.spec (.heap h) ctx
      (.app "spec_object_get_prop_2" [location i,.key k,answer h (a.own k)]) (answer h d))) :
    searchRel h i k d := by
  apply Derives.red_spec_object_get_prop (box (.heap h)) (box ctx) (box (location i))
    (box (.key k)) (box (.app "builtin_get_prop_default" [])) (box (answer h d))
  · exact ⟨⟨a,live⟩,.tail _ (.head _)⟩
  exact Derives.red_spec_object_get_prop_1_default (box (.heap h)) (box ctx)
    (box (location i)) (box (.key k)) (box (answer h (a.own k))) (box (answer h d))
    (own_of_node live k) rest

theorem liftSearch {fuel hit} (r : Search h i k fuel hit) :
    searchRel h i k (hit.map Found.descriptor) := by
  induction r with
  | @own i a k d n live hd =>
    apply startSearch live
    rw [hd]
    exact Derives.red_spec_object_get_prop_2_not_undef (box (.heap h)) (box (.heap h))
      (box ctx) (box (location i)) (box (.key k)) (box (.attr d))
  | @missing i a k n live hd hp =>
    apply startSearch live
    rw [hd]
    apply Derives.red_spec_object_get_prop_2_undef (box (.heap h)) (box (.heap h))
      (box ctx) (box (location i)) (box (.key k)) (box (.val (.primitive .null)))
      (box (answer h none))
    · exact ⟨a,live,by rw [hp]; rfl⟩
    exact Derives.red_spec_object_get_prop_3_null (box (.heap h))
      (box ctx) (box (location i)) (box (.key k))
  | @parent i a k j n hit live hd hp _ ih =>
    apply startSearch live
    rw [hd]
    apply Derives.red_spec_object_get_prop_2_undef (box (.heap h)) (box (.heap h))
      (box ctx) (box (location i)) (box (.key k)) (box (location j))
      (box (answer h (hit.map Found.descriptor)))
    · exact ⟨a,live,by rw [hp]; rfl⟩
    exact Derives.red_spec_object_get_prop_3_not_null (box (.heap h))
      (box ctx) (box (location i)) (box (.key k)) (box (location j))
      (box (answer h (hit.map Found.descriptor))) ih

def output (ans : Outcome S Objects.Value) : D S :=
  .app "out_ter" [.heap ans.2,match ans.1 with
    | .normal v => .val v
    | .throwValue v => .app "res_throw" [.val v]
    | .typeError => .app "typeError" []]

def CallsOK (call : Calls S) (h : Heap S) (recv : Objects.Value) (d : Option Descriptor) : Prop :=
  match d with
  | some (.accessor (some f) _ _ _) =>
      Derives (model S) (.expr (.heap h) ctx
        (.app "spec_call" [location f,.val recv,.app "nil" []]) (output (call f recv [] h)))
  | _ => True

variable {call : Calls S} {recv : Objects.Value} {ans : Outcome S Objects.Value}

theorem liftRead {d} (r : Read call h recv d ans) (ok : CallsOK call h recv d) :
    Derives (model S) (.expr (.heap h) ctx
      (.app "spec_object_get_2" [.val recv,answer h d]) (output ans)) := by
  cases r with
  | absent =>
    exact Derives.red_spec_object_get_2_undef (box (.heap h)) (box (.heap h)) (box ctx)
      (box (.val recv))
  | @data v w e c =>
    exact Derives.red_spec_object_get_2_data (box (.heap h)) (box (.heap h)) (box ctx)
      (box (.val recv)) (box (.attr (.data v w e c))) (box (.val v)) rfl
  | @missing s e c =>
    apply Derives.red_spec_object_get_2_accessor (box (.heap h)) (box (.heap h)) (box ctx)
      (box (.val recv)) (box (.attr (.accessor none s e c))) (box (output (.normal .undef,h)))
    exact Derives.red_spec_object_get_3_accessor_undef (box (.heap h)) (box ctx) (box (.val recv))
  | @getter f s e c =>
    apply Derives.red_spec_object_get_2_accessor (box (.heap h)) (box (.heap h)) (box ctx)
      (box (.val recv)) (box (.attr (.accessor (some f) s e c))) (box (output (call f recv [] h)))
    exact Derives.red_spec_object_get_3_accessor_object (box (.heap h)) (box ctx)
      (box (.val recv)) (box (location f)) (box (output (call f recv [] h))) ok

def JSGet (h : Heap S) (i : ObjectId) (k : Key) (ans : Outcome S Objects.Value) :=
  Derives (model S) (.expr (.heap h) ctx (.app "spec_object_get" [location i,.key k]) (output ans))

theorem liftGet {fuel} (r : Get call h i k (.object i) fuel ans)
    (ok : ∀ hit, Search h i k fuel hit → CallsOK call h (.object i) (hit.map Found.descriptor)) :
    JSGet h i k ans := by
  obtain ⟨hit,search,read⟩ := r
  apply Derives.red_spec_object_get (box (.heap h)) (box ctx) (box (location i)) (box (.key k))
    (box (.app "builtin_get_default" [])) (box (output ans))
  · have live : ∃ o, h.node i = some o := by
      cases search <;> exact ⟨_,by assumption⟩
    exact ⟨live,.head _⟩
  exact Derives.red_spec_object_get_1_default (box (.heap h)) (box ctx)
    (box (location i)) (box (location i)) (box (.key k))
    (box (answer h (hit.map Found.descriptor))) (box (output ans))
    (liftSearch search) (liftRead read (ok hit search))

theorem fromExecutable {fuel} (e : Objects.get call h i k (.object i) fuel = some ans)
    (ok : ∀ hit, Search h i k fuel hit → CallsOK call h (.object i) (hit.map Found.descriptor)) :
    JSGet h i k ans :=
  liftGet (Objects.get_iff.mpr e) ok
end JsProof.JSCert.Ordinary

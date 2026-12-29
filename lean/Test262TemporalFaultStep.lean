import Test262TemporalFaultInitial

/-!
The options object is evaluated after the first argument. When it is
omitted the arguments list has length one. An exception is allocated
in the calling realm and must match the expected constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

inductive Settings (r : Realm) (w : World S) (i : ObjectId) :
    Bool → List Objects.Value → World S → Prop where
  | absent : Settings r w i false [.object i] w
  | present (opt : ObjectId) (t : World S)
      (index : opt = w.heap.nodes.length)
      (created : t = w.push (TemporalMerge.options r.base) none)
      (get : ∀ call, Get call t.heap opt (GeneratorMeta.key "overflow") (.object opt) 1
         (.normal (GeneratorMeta.str "reject"),t.heap)) :
      Settings r w i true [.object i,.object opt] t

variable {S : Type} {w u t : World S} {r : Realm} {p : Params} {x : Option Base}

theorem settings (r : Realm) (w : World S) (i : ObjectId) (reject : Bool) :
    ∃ args t, Settings r w i reject args t ∧ w.extendsHeap t := by
  cases reject with
  | false => exact ⟨_,_,.absent,w.unchanged⟩
  | true =>
    obtain ⟨_,node,slot,ex⟩ := w.push_state (TemporalMerge.options r.base) none
    have atOpt : TemporalMerge.OptionAt r.base _ _ := ⟨node,slot⟩
    exact ⟨_,_,.present _ _ rfl rfl atOpt.read,ex⟩

def shape (r : Realm) (p : Params) (w : World S) : Option Base → Prop
  | none => True
  | some a => Ready r p a w

theorem preserve (h : shape r p w x) (ex : w.extendsHeap t) : shape r p t x := by
  cases x with
  | none => trivial
  | some a => exact Ready.kept h ex

inductive Invocation (strict : Bool) (r : Realm) (p : Params) (w : World S)
    (args : List Objects.Value) (u : World S) : Option Base → Prop where
  | factory (method : TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory) :
      Invocation strict r p w args u none
  | change {a : Base} (ready : Ready r p a w)
      (read : ∀ call, Get call w.heap a.id (GeneratorMeta.key "with") (.object a.id) 2
        (.normal (.object r.fn),w.heap))
      (entered : ∀ next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit),
       enter u.slots (.require p.kind.family) (.object a.id) args u.heap next =
         next a.id args u.heap)
      (localFields : (localDay a.origin (payload p a.value a.origin)).bind
        a.value.calendarYear.atDay = some (a.value.place.month,a.value.place.day)) :
      Invocation strict r p w args u (some a)

def expected : Civil.Fault.Class → TemporalTypes.Fault
  | .missing => .type
  | .invalid => .range

structure Step (strict : Bool) (r : Realm) (p : Params) (x : Option Base)
    (w : World S) (a : Trial) (t : World S) : Prop where
  admissible : allowed p (x.map Base.value) a.bag
  result : Civil.Fault.Fails p.system p.kind (combined p (x.map Base.value) a.bag)
    a.reject a.expected
  ordered : ∃ i b args u, Made r a.bag w i b ∧
    Settings r b i a.reject args u ∧ Invocation strict r p w args u x ∧
    TemporalTypes.Caught r.base r.typeError u t (expected a.expected)
  kept : w.extendsHeap t

theorem step {a : Trial} (strict : Bool) (live : Live r p w) (h : shape r p w x)
    (ok : a.accept p (x.map Base.value)) : ∃ t, Step strict r p x w a t := by
  obtain ⟨allowedArgs,done⟩ := Bool.and_eq_true_iff.mp ok
  have plainArgs := (Bool.and_eq_true_iff.mp allowedArgs).1
  obtain ⟨i,b,made⟩ := make (r := r) live.clean plainArgs
  obtain ⟨args,u,opts,post⟩ := settings r b i a.reject
  have ex := World.append made.kept post
  obtain ⟨t,caught,keep⟩ := TemporalTypes.caught (live.keep ex).global (expected a.expected)
  refine ⟨t,allowedArgs,Civil.Fault.classified (of_decide_eq_true done),
    ⟨i,b,args,u,made,opts,?_,caught⟩,World.append ex keep⟩
  cases x with
  | none => exact .factory (live.lookup strict)
  | some orig =>
    have ready : Ready r p orig w := h
    exact .change ready (ready.lookup live) ((ready.kept ex).entered _) ready.back

end JsProof.Test262.TemporalFault

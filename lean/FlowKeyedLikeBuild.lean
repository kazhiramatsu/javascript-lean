import FlowKeyedLikeFields

/-!
The class case acquires a separate prototype before allocating the
receiver. A set-like object does not carry the Set internal slot. The
new binding is published only after successful property definition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedLikeComposition
open Objects Flow.Linear KeyedLike
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedTable (Binding)
open KeyedCombine (Call)
open KeyedConstructorComposition (patch patch_eq fresh fresh_eq)
open KeyedConstruction (ask_store)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedLike.State} {a u : KeyedTable.State} {h : World}
  {i : ObjectId} {v : V} {arg : Instance} {r : Keyed.Record} {table : Keyed.Table}
  {c : Call} {fuel : Nat} {cmd : Cmd} {xs ys : List Cmd} {p : KeyedLike.Program}
  {strict helpers : Bool}


abbrev Plan := Code KeyedLike.State

def shell (s : KeyedTable.State) : Style → Query.Op (ObjectId × World)
  | .instanceOfClass =>
    let parent : ClassDefinition.Parent :=
      ⟨ObjectBox.Brand.function.prototype,some ObjectBox.Brand.ordinary.prototype⟩
    fetch (ClassBuild.build s.heap "" parent) fun (cls,t) => .done (cls.prototype,t)
  | .object => isolate s.heap (fresh KeyedTable.object)
  | .array xs =>
    (isolate s (KeyedTableComposition.literalArray (xs.map Objects.Value.primitive))).bind fun
      | (.object i,t) => .done (i,t.heap)
      | _ => .blocked "array materialization did not yield an object"

theorem shell_eq (s : KeyedTable.State) (style : Style) :
    Query.eval (shell s style) = KeyedLike.shell s style := by
  cases style with
  | instanceOfClass => rw [shell,Query.lookup,KeyedLike.shell];rfl
  | object => rw [shell,Query.run,fresh_eq,KeyedLike.shell]
  | array =>
    rw [shell,Query.bind,Query.run,KeyedTableComposition.literal_eq,KeyedLike.shell]
    apply continue_eq;rintro ⟨v,_⟩;cases v <;> rfl

def createArg (s : KeyedTable.State) (shape : Shape) : Query.Op (Instance × KeyedTable.State) :=
  (shell s shape.style).bind fun (i,h) =>
  (isolate h (installSize shape i)).bind fun (getter,t) =>
  (isolate t (install shape.style i Keyed.hasKey)).bind fun (f,u) =>
  (isolate u (install shape.style i Keyed.keysKey)).bind fun (g,w) =>
    let (self,z) := receiver w i shape.style
    .done (⟨self,shape,getter,f,g⟩,{s with heap := z})

theorem create_eq (s : KeyedTable.State) (shape : Shape) :
    Query.eval (createArg s shape) = build s shape := by
  rw [createArg,Query.bind,shell_eq,build]
  apply continue_eq;rintro ⟨i,h⟩
  rw [Query.bind,Query.run,size_eq]
  apply continue_eq;rintro ⟨_,t⟩
  rw [Query.bind,Query.run,install_eq]
  apply continue_eq;rintro ⟨_,u⟩
  rw [Query.bind,Query.run,install_eq];rfl

theorem built {shape : Shape} :
    Trace (createArg a shape) () (arg,u) () ↔ Built a shape arg u := by
  rw [Trace,Query.trace,create_eq,build_iff]

theorem no_slot {shape : Shape} (made : Trace (createArg a shape) () (arg,u) ()) :
    u.tables = a.tables := (built.mp made).no_slot

def declare (b : Binding) (x : String) (shape : Shape) : Plan Unit :=
  .read fun s =>
  insist s.arg.isNone <|
  insist (KeyedCombine.writable s.data b x) <|
  ask (createArg s.data shape) fun (arg,t) =>
    .write ⟨KeyedTable.assign t b x (.object arg.self),some arg⟩ (.done ())

theorem declare_eq (b : Binding) (x : String) (shape : Shape) (s : KeyedLike.State) :
    store (declare b x shape) s = create s b x shape := by
  rw [declare,store_read,store_test,create]
  apply continue_eq;intro _
  rw [store_test]
  apply continue_eq;intro _
  rw [ask_store,create_eq];rfl

theorem declared {shape : Shape} {b : Binding} {x : String} :
    Trace (declare b x shape) s () t ↔ Created s b x shape t := by
  rw [Trace,store_trace,declare_eq,create_iff]

end JsProof.Test262.KeyedLikeComposition

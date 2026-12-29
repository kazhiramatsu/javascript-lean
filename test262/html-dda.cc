// The Test262 IsHTMLDDA host surface for callable and equality observations.
// Build against the headers for the exact Node binary running the child.
#include <node.h>
#include <v8.h>

namespace {
using namespace v8;

enum Count : uint32_t { kEmptyList, kUndefined, kEmptyString, kOther, kConstruct, kSize };

void Reject(Isolate* isolate, const char* message) {
  Local<String> text;
  if (String::NewFromUtf8(isolate, message).ToLocal(&text))
    isolate->ThrowException(Exception::TypeError(text));
}

void Call(const FunctionCallbackInfo<Value>& args) {
  auto* isolate = args.GetIsolate();
  auto context = isolate->GetCurrentContext();
  // The observer belongs to the child, never to the guest global.
  auto trace = args.Data().As<Array>();
  auto index = args.IsConstructCall() ? kConstruct :
               args.Length() == 0 ? kEmptyList :
               args[0]->IsUndefined() ? kUndefined :
               args[0]->IsString() && args[0].As<String>()->Length() == 0
                   ? kEmptyString : kOther;
  Local<Value> old;
  if (!trace->Get(context, index).ToLocal(&old)) return;
  if (!old->IsUint32()) return Reject(isolate, "Invalid IsHTMLDDA trace");
  const auto count = old.As<Uint32>()->Value();
  if (!trace->Set(context, index, Integer::NewFromUnsigned(isolate, count + 1))
           .FromMaybe(false))
    return Reject(isolate, "Unavailable IsHTMLDDA trace");
  if (index == kOther || index == kConstruct)
    return Reject(isolate, "Unsupported IsHTMLDDA call");
  args.GetReturnValue().SetNull();
}

void Create(const FunctionCallbackInfo<Value>& args) {
  auto* isolate = args.GetIsolate();
  auto outer = isolate->GetCurrentContext();
  Local<Context> guest;
  if (args.Length() != 1 || !args[0]->IsObject() ||
      !args[0].As<Object>()->GetCreationContext(isolate).ToLocal(&guest) || guest == outer)
    return Reject(isolate, "Expected a fresh realm anchor");

  auto trace = Array::New(isolate, kSize);
  for (uint32_t n = 0; n < kSize; ++n)
    if (!trace->CreateDataProperty(outer, n, Integer::New(isolate, 0)).FromMaybe(false))
      return Reject(isolate, "Failed to initialize IsHTMLDDA trace");

  Local<Object> instance;
  {
    Context::Scope scope(guest);
    auto type = ObjectTemplate::New(isolate);
    type->MarkAsUndetectable();
    type->SetCallAsFunctionHandler(Call, trace);
    if (!type->NewInstance(guest).ToLocal(&instance)) return;
    // Do not expose the anonymous constructor synthesized by ObjectTemplate.
    // The closed profile uses an unmodified plain object as its realm anchor.
    if (!instance->SetPrototypeV2(guest, args[0].As<Object>()->GetPrototypeV2()).FromMaybe(false))
      return Reject(isolate, "Failed to set IsHTMLDDA realm prototype");
  }
  if (!instance->IsUndetectable() || !instance->IsCallable() || instance->IsConstructor())
    return Reject(isolate, "Incompatible IsHTMLDDA instance");
  Local<Value> fields[] = {instance, trace,
    Boolean::New(isolate, instance->IsCallable()),
    Boolean::New(isolate, instance->IsConstructor())};
  args.GetReturnValue().Set(Array::New(isolate, fields, 4));
}
void Init(Local<Object> exports, Local<Value>, Local<Context> context, void*) {
  auto* isolate = Isolate::GetCurrent();
  v8::Local<v8::Function> create;
  if (!v8::Function::New(context, Create, {}, 1, v8::ConstructorBehavior::kThrow)
           .ToLocal(&create)) return;
  auto name = v8::String::NewFromUtf8Literal(isolate, "create");
  if (!exports->CreateDataProperty(context, name, create).FromMaybe(false))
    Reject(isolate, "Failed to export IsHTMLDDA factory");
}
}  // namespace

NODE_MODULE_CONTEXT_AWARE(html_dda, Init)

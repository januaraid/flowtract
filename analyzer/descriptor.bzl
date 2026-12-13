"""One serialized google.protobuf.FileDescriptorSet for a proto_library and everything it imports.

Bazel writes one descriptor set per proto_library (the files of that target only). A FileDescriptorSet has a
single repeated field, so the concatenation of serialized sets is the serialized set of all their files. The
order is the post-order of the dependency graph (a file comes after the files it imports), which Bazel computes
from the labels and not from the machine.
"""

load("@com_google_protobuf//bazel/common:proto_info.bzl", "ProtoInfo")

def _impl(ctx):
    sets = depset(transitive = [d[ProtoInfo].transitive_descriptor_sets for d in ctx.attr.deps], order = "postorder").to_list()
    out = ctx.actions.declare_file(ctx.attr.out)
    ctx.actions.run_shell(
        inputs = sets,
        outputs = [out],
        command = "cat " + " ".join(["'%s'" % f.path for f in sets]) + " > '%s'" % out.path,
    )
    return [DefaultInfo(files = depset([out]))]

transitive_descriptor_set = rule(
    implementation = _impl,
    attrs = {
        "deps": attr.label_list(providers = [ProtoInfo]),
        "out": attr.string(mandatory = True),
    },
)

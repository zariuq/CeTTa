; A message is data. Only the receiver decides how to read it.
(: receiver:arguments (AbtSignature receiver:ask (Fields target topic data) Bind0))
(: (Strategy receiver:ask) (seq))
(= (receiver:ask $target $topic $data)
   (__cetta_lib_receive $target $topic $data))

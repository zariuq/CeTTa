; Supply the compiled policy as &image and the exported request as &job.
!(import! &self guest)
!(guest:readings (document:text &image) (document:text &job) 600000)

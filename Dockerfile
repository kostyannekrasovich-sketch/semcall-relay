FROM node:20-alpine

WORKDIR /app

COPY --chown=node:node package.json ./
RUN npm install --omit=dev && chown -R node:node /app

COPY --chown=node:node server.mjs ./

ENV PORT=7860
ENV NODE_ENV=production

USER node

EXPOSE 7860

HEALTHCHECK --interval=30s --timeout=5s --start-period=15s --retries=3 \
  CMD node -e "fetch('http://127.0.0.1:'+(process.env.PORT||7860)+'/health').then(r=>process.exit(r.ok?0:1)).catch(()=>process.exit(1))"

CMD ["node", "server.mjs"]
